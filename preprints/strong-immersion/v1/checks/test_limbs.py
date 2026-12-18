"""Enumerate the limb sets and maximum-union families in small planted graphs."""

from collections import Counter
from itertools import combinations
import json
import os
from pathlib import Path
import random

import networkx as nx

from checker import Graph, check_trails, expect_rejection, verify
from common import consolidate, cut, erase_cycles, graph, identity, max_paths, subsets, vertices_on


def connected(g):
    support = nx.Graph()
    support.add_nodes_from(g.labels)
    support.add_edges_from(g.edges.values())
    return nx.is_connected(support)


def high_vertices(g, h):
    return [v for v, degree in g.degrees().items() if degree >= h]


def separating_cut(g, terminals, limit):
    """Return one shore with at most limit edges separating two terminals."""
    if len(terminals) < 2:
        return None
    terminals = set(terminals)
    # Use one orientation per bipartition.
    first, *rest = g.labels
    for extra in subsets(rest):
        side = extra | {first}
        if (side & terminals) and (terminals - side) and len(cut(g.edges, side)) <= limit:
            return side
    return None


def sample(rng, k, cluster):
    if cluster:
        n = 2 * rng.randint(2, 4)
        pairs = [(i, i + 1) for i in range(0, n, 2) for _ in range(rng.randint(8, 10))]
        for i in range(1, n - 1, 2):
            pairs.extend([(i, i + 1)] * rng.choice((k, k, k + 1)))
        if rng.randrange(2):
            pairs.append((0, n - 1))
        root = n + 1
        pairs.extend([(0, n)] * k)
        pairs.extend([(n, root)] * k)
    else:
        n = rng.randint(4, 8)
        root = n
        pairs = [tuple(rng.sample(range(n), 2)) for _ in range(rng.randint(n, 4 * n))]
        pairs.extend((root, rng.randrange(n)) for _ in range(k))
    p = graph(range(root + 1), pairs)
    order = sorted(cut(p.edges, {root}))
    rng.shuffle(order)
    p.marks[root] = tuple(order)
    for v, d in p.degrees().items():
        if v != root and d < 8 and rng.randrange(3) == 0:
            order = sorted(cut(p.edges, {v}))
            rng.shuffle(order)
            p.marks[v] = tuple(order)
    return p, root


def limb_sets(p, root, high, k):
    return [side for side in subsets(v for v in p.labels if v != root)
            if len(side) < len(p.labels) - 1 and side.intersection(high)
            and len(cut(p.edges, side)) == k]


def ground_and_compare(p, root, side, goal, k, h):
    linkage = max_paths(p.edges, root, goal)
    assert len(linkage) == k
    boundary = cut(p.edges, side)
    routes, grounding, numbering = {}, {}, {}
    grounded_edges = set()
    for path in linkage:
        crossing, = [e for e in path if e in boundary]
        i = path.index(crossing)
        prefix, suffix = path[:i + 1], path[i + 1:]
        routes[crossing] = prefix
        numbering[path[0]] = crossing
        start = vertices_on(p.edges, root, prefix)[-1]
        vertices = vertices_on(p.edges, start, suffix)
        assert vertices[-1] == goal and set(vertices) <= side
        assert len(set(vertices)) == len(vertices)
        assert not grounded_edges.intersection(suffix)
        grounded_edges.update(suffix)
        grounding[crossing] = suffix
    assert grounding.keys() == boundary
    order = tuple(numbering[e] for e in p.marks[root])
    port = "limb root"
    limb = consolidate(p, {port: p.labels.keys() - side},
                       labels={port: p.labels[root]}, marks={port: order})
    for e, (u, v) in limb.edges.items():
        if e not in boundary:
            routes[e] = (e,)
        elif v == port:
            routes[e] = tuple(reversed(routes[e]))
    verify(limb, p, {**identity(side), port: root}, routes)
    assert len(limb.labels) < len(p.labels) and connected(limb)
    assert limb.degrees()[port] == k
    assert all(limb.degrees()[v] == p.degrees()[v] for v in side)
    assert separating_cut(limb, [port, *high_vertices(limb, h)], k - 1) is None
    return order, grounding


def families(limbs, start=0, selected=(), covered=frozenset()):
    yield selected, covered
    for i in range(start, len(limbs)):
        if not covered.intersection(limbs[i]):
            yield from families(limbs, i + 1, (*selected, i), covered | limbs[i])


def build_torso(p, limbs, family, data=None):
    groups = {("port", j): limbs[j] for j in family}
    orders = {port: data[port[1]][1] for port in groups} if data is not None else {}
    return consolidate(p, groups, marks=orders)


def check_torso_immersion(p, torso, family, data, totals):
    ports = {("port", j): data[j][0] for j in family}
    mapping = {v: ports.get(v, v) for v in torso.labels}
    trails, ends = {}, {}
    for e, (u, v) in torso.edges.items():
        start = data[u[1]][2][e] if u != mapping[u] else ()
        end = data[v[1]][2][e] if v != mapping[v] else ()
        ends[e] = (start[-1] if start else e, end[-1] if end else e)
        trails[e] = (*reversed(start), e, *end)
    check_trails(torso, p, mapping, trails, ends)
    routes = {e: erase_cycles(p.edges, mapping[u], trails[e]) for e, (u, _) in torso.edges.items()}
    assert all((path[0], path[-1]) == ends[e] for e, path in routes.items())
    # Lemma 4.3 claims a strong immersion for the torso. Its ports are
    # marked and its chosen high images are unmarked.
    verify(Graph(dict.fromkeys(torso.labels, 0), torso.edges),
           Graph(dict.fromkeys(p.labels, 0), p.edges), mapping, routes)
    if trails and not totals["torso image revisits rejected"]:
        e = next(iter(trails))
        u, _ = torso.edges[e]
        start, extra = mapping[u], "extra"
        host = Graph({**p.labels, extra: 0},
                     {**p.edges, "out": (start, extra), "back": (extra, start)})
        bad = {**trails, e: ("out", "back", *trails[e])}
        assert erase_cycles(host.edges, start, bad[e]) == routes[e]
        expect_rejection(torso, host, mapping, bad, "branch vertex inside route",
                         check=check_trails)
        totals["torso image revisits rejected"] += 1


def main():
    seed, h = 4203, 8
    rng = random.Random(seed)
    totals = Counter()
    control = None
    for k in (1, 2, 3):
        while totals[f"k={k}"] < 100:
            totals["candidates"] += 1
            g, root = sample(rng, k, totals["candidates"] % 2 == 0)
            high = high_vertices(g, h)
            if not high or not connected(g) or separating_cut(g, [root, *high], k - 1) is not None:
                continue
            totals[f"k={k}"] += 1
            limbs = limb_sets(g, root, high, k)
            totals["limb sets"] += len(limbs)
            data = {}
            for j, side in enumerate(limbs):
                for goal in sorted(side.intersection(high)):
                    order, grounding = ground_and_compare(g, root, side, goal, k, h)
                    data.setdefault(j, (goal, order, grounding))
                    totals["rooted comparisons and groundings"] += 1
            choices = list(families(limbs))
            best = max(len(covered) for _, covered in choices)
            for family, covered in choices:
                if len(covered) == best:
                    torso = build_torso(g, limbs, family, data)
                    assert connected(torso)
                    assert separating_cut(torso, high_vertices(torso, h), k) is None
                    check_torso_immersion(g, torso, family, data, totals)
                    totals["largest-union families"] += 1
                elif all(side & covered for side in limbs):
                    totals["maximal smaller families"] += 1
                    torso = build_torso(g, limbs, family)
                    high_torso = high_vertices(torso, h)
                    witness = separating_cut(torso, high_torso, k)
                    if witness is not None:
                        totals["maximal families failing"] += 1
                        if control is None:
                            control = {
                                "candidate": totals["candidates"], "h": h, "k": k, "root": root,
                                "vertices": list(g.labels), "edges_in_id_order": list(g.edges.values()),
                                "root_order": g.marks[root], "high_vertices": high,
                                "maximal_family": [sorted(limbs[i]) for i in family],
                                "largest_family": [sorted(limbs[i]) for i in
                                                   next(f for f, u in choices if len(u) == best)],
                                "torso_ports": {str(i): sorted(limbs[i]) for i in family},
                                "torso_shore": sorted(witness, key=repr),
                                "torso_cut_edges": sorted(cut(torso.edges, witness)),
                                "separated_high_vertices": [next(v for v in high_torso if v in witness),
                                                            next(v for v in high_torso if v not in witness)],
                            }
    assert control is not None
    results = Path(os.environ.get("FINITE_CHECK_RESULTS", Path(__file__).with_name("results")))
    destination = results / "limbs-maximal-control.json"
    destination.write_text(json.dumps(control, indent=2) + "\n")
    print(f"limbs seed {seed}: {totals['candidates']} candidates; 100 accepted each for k=1,2,3")
    for key in ("limb sets", "rooted comparisons and groundings", "largest-union families",
                "maximal smaller families", "maximal families failing", "torso image revisits rejected"):
        print(f"{key}: {totals[key]}")
    print(f"first failing maximal family: candidate {control['candidate']}")


if __name__ == "__main__":
    main()
