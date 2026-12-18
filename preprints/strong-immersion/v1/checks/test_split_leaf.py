"""Section 7.1 by exhaustive searches on the original, split and line graphs."""

from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations
import json
import os
from pathlib import Path
import random

import networkx as nx

from checker import verify
from common import graph


RESULTS = Path(os.environ.get("FINITE_CHECK_RESULTS", Path(__file__).with_name("results")))


def disjoint(options, used=0):
    """Pick one route per leaf pair, with disjoint edge masks."""
    if not options:
        return ()
    for mask, route in options[0]:
        if not mask & used:
            rest = disjoint(options[1:], used | mask)
            if rest is not None:
                return (route, *rest)
    return None


class EdgePaths:
    def __init__(self, edges):
        self.adj = defaultdict(list)
        for i, (e, (u, v)) in enumerate(edges.items()):
            self.adj[u].append((v, e, 1 << i))
            if u != v:
                self.adj[v].append((u, e, 1 << i))
        self.routes = {}

    def between(self, start, end):
        """Generate simple paths between leaves."""
        if (start, end) not in self.routes:
            found = {}

            def visit(u, seen, used, route):
                for v, e, bit in self.adj[u]:
                    if used & bit:
                        continue
                    if v == end:
                        found.setdefault(used | bit, (*route, e))
                    elif v not in seen:
                        visit(v, seen | {v}, used | bit, (*route, e))

            visit(start, {start}, 0, ())
            self.routes[start, end] = tuple(found.items())
        return self.routes[start, end]


class LinePaths:
    def __init__(self, edges):
        incident = defaultdict(list)
        self.graph = nx.Graph()
        self.graph.add_nodes_from(edges)
        for e, (u, v) in edges.items():
            incident[u].append(e)
            incident[v].append(e)
        for around in incident.values():
            self.graph.add_edges_from(combinations_with_replacement(around, 2))
        self.graph.remove_edges_from(list(nx.selfloop_edges(self.graph)))
        self.bit = {v: 1 << i for i, v in enumerate(edges)}
        self.neighbours = {v: sum(self.bit[w] for w in self.graph[v]) for v in edges}
        self.routes = {}

    def between(self, start, end):
        if (start, end) not in self.routes:
            options = []
            end_bit = self.bit[end]

            def visit(v, forbidden, mask):
                # A chord can always be shortcut in a vertex-disjoint solution.
                # Enumerate just the induced paths to avoid those supersets.
                if self.neighbours[v] & end_bit and not forbidden & end_bit:
                    options.append(mask | end_bit)
                    return
                for w in self.graph[v]:
                    bit = self.bit[w]
                    if not (forbidden | mask) & bit:
                        visit(w, forbidden | self.neighbours[v], mask | bit)

            visit(start, 0, self.bit[start])
            self.routes[start, end] = options
        return self.routes[start, end]

    def linkage(self, pairs):
        terminals = {v for pair in pairs for v in pair}
        if len(terminals) != 2 * len(pairs):
            return False
        candidates = sorted((self.between(a, b) for a, b in pairs), key=len)
        occupied = {0}
        for options in candidates:
            occupied = {used | path for used in occupied for path in options if not used & path}
            if not occupied:
                return False
        return True


class DirectRoutes:
    """Classify connected edge subsets in the original host by their degrees."""

    def __init__(self, host):
        self.candidates = defaultdict(list)
        for size in range(1, len(host.edges) + 1):
            for selection in combinations(enumerate(host.edges), size):
                adjacency = defaultdict(list)
                for _, e in selection:
                    u, v = host.edges[e]
                    adjacency[u].append((e, v))
                    adjacency[v].append((e, u))
                if any(len(around) > 2 for around in adjacency.values()):
                    continue
                first = next(iter(adjacency))
                seen, stack = {first}, [first]
                while stack:
                    for _, v in adjacency[stack.pop()]:
                        if v not in seen:
                            seen.add(v)
                            stack.append(v)
                if seen != adjacency.keys():
                    continue
                ends = [v for v, around in adjacency.items() if len(around) == 1]
                if ends:
                    u, v = ends
                    pairs = ((u, v), (v, u))
                else:
                    pairs = tuple((v, v) for v in adjacency)
                mask = sum(1 << i for i, _ in selection)
                for start, end in pairs:
                    route, remaining, current = [], {e for _, e in selection}, start
                    while remaining:
                        e, current = next((e, v) for e, v in adjacency[current] if e in remaining)
                        route.append(e)
                        remaining.remove(e)
                    assert current == end
                    interior = seen - {start, end}
                    self.candidates[start, end].append((mask, tuple(route), interior))

    def linkage(self, endpoints, images):
        states = {0: ()}
        for pair in endpoints:
            states = {used | mask: (*routes, route)
                      for mask, route, interior in self.candidates[pair] if not interior & images
                      for used, routes in states.items() if not used & mask}
            if not states:
                return None
        return next(iter(states.values()))


class SplitLeaves:
    def __init__(self, host, images, subdivide):
        self.subdivide = subdivide
        if subdivide:
            first = {(e, slot): ends for e, (u, v) in host.edges.items()
                     for slot, ends in enumerate(((u, ("midpoint", e)), (("midpoint", e), v)))}
        else:
            first = {(e, 0): ends for e, ends in host.edges.items()}
        self.leaves = {v: [] for v in images}
        self.leaf_edges = {}
        self.edges = {}
        self.order = {}
        for edge, ends in first.items():
            replacement = []
            for i, v in enumerate(ends):
                if v in images:
                    leaf = ("leaf", edge, i)
                    self.order[leaf] = len(self.order)
                    self.leaves[v].append(leaf)
                    self.leaf_edges[leaf] = edge
                    v = leaf
                replacement.append(v)
            self.edges[edge] = tuple(replacement)
        assert Counter(v for ends in self.edges.values() for v in ends
                       if v in self.order) == Counter(self.order.keys())
        self.path_finder = EdgePaths(self.edges)
        self.line_finder = LinePaths(self.edges)
        if subdivide:
            assert len(set(self.leaf_edges.values())) == len(self.leaf_edges), "leaf edges are shared"
        self.answers = {}

    def choices(self, ends, used=frozenset(), viable_only=False):
        if not ends:
            yield ()
            return
        u, v = ends[0]
        for a in self.leaves[u]:
            if a in used:
                continue
            for b in self.leaves[v]:
                if b == a or b in used:
                    continue
                if u == v and self.order[b] < self.order[a]:
                    continue
                if viable_only and not self.path_finder.between(a, b):
                    continue
                for other in self.choices(ends[1:], used | {a, b}, viable_only):
                    yield ((a, b), *other)

    def linkage(self, chosen, totals, omission_control=False):
        """Solve on edges first, then audit the same matching on line vertices."""
        canonical = tuple(sorted(tuple(sorted((self.order[a], self.order[b])))
                                 for a, b in chosen))
        assert len({leaf for pair in canonical for leaf in pair}) == 2 * len(canonical), "leaf reused"
        if canonical not in self.answers:
            # The cache identifies permutations and reversals of pairs.
            leaves = list(self.order)
            pairs = tuple((leaves[a], leaves[b]) for a, b in canonical)
            edge_solution = disjoint(sorted((self.path_finder.between(a, b) for a, b in pairs),
                                            key=len)) is not None
            ends = [(self.leaf_edges[a], self.leaf_edges[b]) for a, b in pairs]
            line_solution = self.line_finder.linkage(ends)
            self.answers[canonical] = edge_solution, line_solution
            if omission_control:
                totals["raw line-graph leaf matchings"] += 1
            else:
                totals["line-graph leaf matchings"] += 1
                totals["positive line-graph leaf matchings"] += line_solution
            if line_solution != edge_solution:
                if omission_control:
                    totals["raw edge and line-graph disagreements"] += 1
                    if not totals["saved line mismatch"]:
                        save_instance("split-leaf-line-graph-control", {
                            "split_edges": list(self.edges.items()), "leaf_pairs": pairs,
                            "terminal_edge_pairs": ends, "edge_answer": edge_solution,
                            "line_answer": line_solution,
                        })
                        totals["saved line mismatch"] += 1
                else:
                    save_instance("split-leaf-discrepancy", {
                        "split_edges": list(self.edges.items()), "leaf_pairs": pairs,
                        "edge_answer": edge_solution, "line_answer": line_solution,
                    })
                    raise AssertionError("edge and line-graph disjoint path searches disagree")
        return self.answers[canonical]

    def project(self, chosen):
        solution = disjoint(tuple(self.path_finder.between(a, b) for a, b in chosen))
        result = []
        for route in solution:
            if self.subdivide:
                assert len(route) % 2 == 0
                originals = []
                for (e, i), (f, j) in zip(route[::2], route[1::2]):
                    assert e == f and i != j
                    originals.append(e)
            else:
                originals = [e for e, _ in route]
            result.append(tuple(originals))
        return result


class HostSearch:
    def __init__(self, host):
        self.host = host
        self.degrees = host.degrees()
        self.direct = DirectRoutes(host)
        self.models = {}

    def model(self, branches, subdivide):
        key = branches, subdivide
        if key not in self.models:
            self.models[key] = SplitLeaves(self.host, branches, subdivide)
        return self.models[key]

    def test_pair(self, pattern, totals, audit_all):
        if len(pattern.labels) > len(self.host.labels) or len(pattern.edges) > len(self.host.edges):
            return False, False, False, False
        pattern_degrees = list(pattern.degrees().values())
        answers = [False] * 4
        for images in permutations(self.host.labels, len(pattern.labels)):
            if any(d > self.degrees[v] for d, v in zip(pattern_degrees, images)):
                continue
            mapping = dict(zip(pattern.labels, images))
            branches = frozenset(images)
            endpoints = [(mapping[u], mapping[v]) for u, v in pattern.edges.values()]
            direct = self.direct.linkage(endpoints, branches)
            if direct is not None:
                verify(pattern, self.host, mapping, dict(zip(pattern.edges, direct)))
                answers[0] = True
            split = self.model(branches, True)
            split_yes = False
            for choice in split.choices(endpoints, viable_only=not audit_all):
                if split.linkage(choice, totals)[0]:
                    if not split_yes:
                        verify(pattern, self.host, mapping, dict(zip(pattern.edges, split.project(choice))))
                        split_yes = True
                    if not audit_all:
                        break
            answers[1] |= split_yes
            if (direct is not None) != split_yes:
                save_instance("split-leaf-discrepancy", instance(pattern, self.host, mapping))
                raise AssertionError("split-leaf and direct searches disagree for an injection")

            raw = self.model(branches, False)
            raw_yes = strict_yes = False
            for choice in raw.choices(endpoints, viable_only=not audit_all):
                edge_answer, line_answer = raw.linkage(choice, totals, omission_control=True)
                if edge_answer and not raw_yes:
                    verify(pattern, self.host, mapping, dict(zip(pattern.edges, raw.project(choice))))
                    raw_yes = True
                strict_yes |= line_answer
                if not audit_all and raw_yes and strict_yes:
                    break
            answers[2] |= raw_yes
            answers[3] |= strict_yes
            if raw_yes != split_yes:
                totals["raw omission injection changes"] += 1
            totals["injections checked"] += 1
        return tuple(answers)


@lru_cache(maxsize=None)
def relabellings(n):
    return tuple(permutations(range(n)))


def orbit_representatives(max_vertices, max_edges):
    """Collapse labelled inputs only by vertex relabelling, with multiplicities."""
    for n in range(max_vertices + 1):
        possible = tuple(combinations_with_replacement(range(n), 2))
        canonical = {}
        for m in range(max_edges + 1):
            for labelled in combinations_with_replacement(possible, m):
                representative = min(tuple(sorted((min(p[u], p[v]), max(p[u], p[v]))
                                                  for u, v in labelled))
                                     for p in relabellings(n))
                canonical[representative] = canonical.get(representative, 0) + 1
        for edges, weight in canonical.items():
            yield graph(range(n), edges), weight


def instance(pattern, host, mapping=None):
    info = {"pattern_vertices": list(pattern.labels), "pattern_edges": list(pattern.edges.values()),
            "host_vertices": list(host.labels), "host_edges": list(host.edges.values())}
    if mapping is not None:
        info["vertex_map"] = mapping
    return info


def save_instance(name, data):
    (RESULTS / (name + ".json")).write_text(json.dumps(data, indent=2) + "\n")


def record(pattern, host, answers, weight, totals, save_control=False):
    brute, split, raw, strict = answers
    assert brute == split
    if raw != split:
        save_instance("split-leaf-omission-change", instance(pattern, host))
    totals["pairs"] += weight
    totals["positive pairs"] += weight * brute
    totals["raw omission pair changes"] += weight * (raw != split)
    totals["distinct-terminal control pair changes"] += weight * (strict != split)
    totals["representative pairs"] += 1
    totals["positive representative pairs"] += brute
    totals["distinct-terminal control representative changes"] += strict != split
    if strict != split and save_control and not totals["saved control"]:
        save_instance("split-leaf-distinct-terminal-control", {
            **instance(pattern, host), "split_leaf": split, "without_subdivision": raw,
            "without_subdivision_requiring_distinct_leaf_edges": strict,
        })
        totals["saved control"] += 1


def random_pairs(rng, count):
    for i in range(count):
        n = rng.randint(4, 7)
        m = rng.randint(6, 9)
        host = graph(range(n), [tuple(rng.choices(range(n), k=2)) for _ in range(m)])
        if i % 2:
            # Positive pairs by choosing a subgraph, including isolated vertices.
            vertices = rng.sample(range(n), rng.randint(1, n))
            edges = [ends for ends in host.edges.values()
                     if all(v in vertices for v in ends) and rng.random() < 0.8]
            pattern = graph(vertices, edges)
        else:
            size = rng.randint(1, 5)
            pattern = graph(range(size), [tuple(rng.choices(range(size), k=2))
                                          for _ in range(rng.randint(1, 7))])
        yield pattern, host


def sample_matchings(search, rng, totals):
    """Audit matchings on every larger host, including rejected graph pairs."""
    for _ in range(8):
        images = frozenset(rng.sample(list(search.host.labels), rng.randint(1, 3)))
        split = search.model(images, True)
        leaves = list(split.order)
        size = min(len(leaves) // 2, rng.randint(1, 3))
        chosen = rng.sample(leaves, 2 * size)
        split.linkage(tuple(zip(chosen[::2], chosen[1::2])), totals)
        totals["extra sampled leaf matchings"] += 1


def print_totals(totals):
    for key in ("pairs", "positive pairs", "representative pairs", "positive representative pairs",
                "injections checked", "line-graph leaf matchings", "positive line-graph leaf matchings",
                "raw line-graph leaf matchings", "raw edge and line-graph disagreements",
                "raw omission pair changes", "raw omission injection changes",
                "distinct-terminal control pair changes", "distinct-terminal control representative changes"):
        print(f"{key}: {totals[key]}")


def main():
    patterns = list(orbit_representatives(3, 3))
    hosts = list(orbit_representatives(4, 5))
    totals = Counter()
    for host, h_weight in hosts:
        search = HostSearch(host)
        for pattern, p_weight in patterns:
            answers = search.test_pair(pattern, totals, audit_all=True)
            record(pattern, host, answers, p_weight * h_weight, totals, save_control=True)
    assert totals["pairs"] == 109 * 3528
    assert totals["distinct-terminal control pair changes"] > 0
    assert totals["raw edge and line-graph disagreements"] > 0
    print(f"exhaustive: {len(patterns)} pattern types and {len(hosts)} host types")
    print(f"labelled inputs represented: {sum(weight for _, weight in patterns)} patterns, "
          f"{sum(weight for _, weight in hosts)} hosts")
    print_totals(totals)

    seed, audit_seed, samples = 7109, 7117, 300
    audit_rng = random.Random(audit_seed)
    totals = Counter({"saved line mismatch": 1})
    for pattern, host in random_pairs(random.Random(seed), samples):
        search = HostSearch(host)
        answers = search.test_pair(pattern, totals, audit_all=False)
        sample_matchings(search, audit_rng, totals)
        record(pattern, host, answers, 1, totals)
    print(f"random seeds {seed}, {audit_seed}: {samples} larger pairs")
    print_totals(totals)
    print(f"extra sampled leaf matchings: {totals['extra sampled leaf matchings']}")


if __name__ == "__main__":
    main()
