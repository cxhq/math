"""Shores, bands, projected cuts, and the two auxiliary packing graphs."""

from collections import Counter, defaultdict
import random
from unittest import TestCase

import networkx as nx

from checker import Graph
from common import cut
from lines import (LINE_SEED, auxiliary_half, full_wire_packing_exists, layout, pack,
                   random_lines, shore_edges, verify_capacity)


def bounded_shores(vertices, edges, earlier, later, w, totals):
    """Enumerate shores below w, omitting components disjoint from all sites."""
    adjacency = defaultdict(Counter)
    support = nx.Graph()
    support.add_nodes_from(vertices)
    for u, v in edges.values():
        adjacency[u][v] += 1
        adjacency[v][u] += 1
        support.add_edge(u, v)
    fixed = earlier | later
    # A component without terminals contributes zero to every minimum cut
    # when kept whole, and is outside the unique smallest minimum shore.
    active = set().union(*(component for component in nx.connected_components(support)
                           if component & fixed))
    free = sorted(active - fixed,
                  key=lambda v: (-sum(adjacency[v][u] for u in fixed), repr(v)))
    left, right = set(earlier), set(later)

    def search(i, cost):
        if cost >= w:
            totals["partial shore assignments pruned"] += 1
            return
        if i == len(free):
            yield cost, left.copy()
            return
        v = free[i]
        for side, opposite in ((left, right), (right, left)):
            side.add(v)
            yield from search(i + 1, cost + sum(adjacency[v][u] for u in opposite))
            side.remove(v)

    yield from search(0, sum(adjacency[v][u] for v in earlier for u in later))


def check_minimum_shores(line, w, totals):
    for i, site in enumerate(line.sites[1:-1], 1):
        edges = shore_edges(line.j, site)
        earlier = set(line.sites[:i])
        shore = line.shores[i]
        value = len(cut(edges, shore))
        assert value < w
        best_key, best_shores = (w, 0), []
        for cost, candidate in bounded_shores(line.j.labels.keys() - {site}, edges,
                                              earlier, set(line.sites[i + 1:]), w, totals):
            assert cost == len(cut(edges, candidate))
            key = cost, len(candidate)
            if key < best_key:
                best_key, best_shores = key, []
            if key == best_key:
                best_shores.append(candidate)
            totals["candidate shores enumerated"] += 1
        assert best_key == (value, len(shore)) and best_shores == [shore]
        totals["internal shores"] += 1


def overlapping_wire_control():
    band = Graph(dict.fromkeys(("x", "y", "w0", "w1", "hub"), 0),
                 {"first": ("w0", "hub"), "second": ("w1", "hub"),
                  "shared": ("hub", "y"), "other": ("hub", "y"), "site": ("x", "y")})
    wire_routes = [("w0", ("first", "shared")), ("w1", ("second", "other"))]
    auxiliary_half(band, {"y"}, ["w0", "w1"], "x", 3, wire_routes, Counter())
    wire_routes[1] = ("w1", ("second", "shared"))
    with TestCase().assertRaisesRegex(AssertionError, "wire prefixes do not supply distinct cut edges"):
        auxiliary_half(band, {"y"}, ["w0", "w1"], "x", 3, wire_routes, Counter())
    return 1


def control(line, w, rng, totals):
    others = [v for v in line.j.labels if v not in line.sites]
    costs = [len(cut(shore_edges(line.j, x), side))
             for x, side in zip(line.sites, line.shores)]
    for attempt in range(8):
        if attempt < 4:
            # Perturb one vertex's bag, preserving nesting.
            i = rng.randrange(len(line.bags))
            if not line.bags[i]:
                continue
            v = rng.choice([v for v in others if v in line.bags[i]])
            new_bag = rng.choice([a for a in range(len(line.bags)) if a != i])
            bad = [side - {v} if a <= new_bag else side | {v}
                   for a, side in enumerate(line.shores)]
        else:
            placement = {v: rng.randrange(len(line.bags)) for v in others}
            bad = [set(line.sites[:i]) | {v for v in others if placement[v] < i}
                   for i in range(len(line.sites))]
        assert all(a | {x} <= b for x, a, b in zip(line.sites, bad, bad[1:]))
        values = [len(cut(shore_edges(line.j, x), side)) for x, side in zip(line.sites, bad)]
        if values == costs:
            continue
        assert all(a >= b for a, b in zip(values, costs))
        broken = layout(line.j, line.sites, bad)
        failures = sum(not full_wire_packing_exists(
            band, *broken.boundaries[i:i + 2], *broken.wires[i:i + 2])
            for i, band in enumerate(broken.bands))
        totals["nonminimum layouts"] += 1
        totals["nonminimum bands"] += len(broken.bands)
        totals["nonminimum layouts failing"] += failures > 0
        totals["nonminimum bands failing"] += failures
        if max(values) < w:
            totals["nonminimum layouts within width"] += 1
            totals["within-width layouts failing"] += failures > 0
        return


def main():
    totals = Counter()
    control_seed = 6129
    rng = random.Random(control_seed)
    for j, sites, w, b in random_lines(totals):
        line = layout(j, sites)
        check_minimum_shores(line, w, totals)
        totals["segments"] += len(line.subdivided.edges)
        totals["wires"] += sum(map(len, line.wires))
        totals["internal boundaries without wires"] += sum(not wire for wire in line.wires[1:-1])
        for i, band in enumerate(line.bands):
            verify_capacity(line, i, b, rng, totals)
            packing = pack(line, i, totals)
            assert len(packing.cut) >= b
            assert full_wire_packing_exists(band, *line.boundaries[i:i + 2], *line.wires[i:i + 2])
            totals["minimum bands with full wire packings"] += 1
        control(line, w, rng, totals)
    assert totals["nonminimum layouts failing"] and totals["internal boundaries without wires"]
    totals["overlapping wire controls rejected"] = overlapping_wire_control()
    print(f"bands seeds {LINE_SEED}, {control_seed}: {totals['generated']} generated")
    for key in ("unpadded", "padded", "weak indices padded", "added vertices",
                "internal shores", "candidate shores enumerated", "partial shore assignments pruned",
                "segments", "wires",
                "internal boundaries without wires", "bands", "exhaustive bands", "sampled bands",
                "capacity shores checked", "wire paths", "packing paths", "auxiliary graphs",
                "auxiliary graphs without wires", "auxiliary cuts enumerated",
                "auxiliary cuts counted by wire prefixes", "minimum bands with full wire packings",
                "overlapping wire controls rejected", "nonminimum layouts",
                "nonminimum layouts failing", "nonminimum bands", "nonminimum bands failing",
                "nonminimum layouts within width", "within-width layouts failing"):
        print(f"{key}: {totals[key]}")


if __name__ == "__main__":
    main()
