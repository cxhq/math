"""Constructions common to the tests for Sections 6.1 through 6.5."""

from collections import Counter
from dataclasses import dataclass
from itertools import combinations
import random

import networkx as nx

from checker import Graph
from common import cut, graph, max_paths, subsets, vertices_on


def terminal_flow(edges, left, right):
    """Contract the two terminal sets for Menger, retaining edge identities."""
    source, sink = object(), object()
    contracted = {}
    for e, (u, v) in edges.items():
        a = source if u in left else sink if u in right else u
        b = source if v in left else sink if v in right else v
        if a != b:
            contracted[e] = a, b
    paths, residual = max_paths(contracted, source, sink, with_shore=True)
    return paths, (residual - {source}) | left


def shore_edges(j, site):
    return {e: ends for e, ends in j.edges.items() if site not in ends}


def shores(j, sites):
    return [set(), *(terminal_flow(shore_edges(j, x), set(sites[:i]),
                                    set(sites[i + 1:]))[1]
                     for i, x in enumerate(sites) if 0 < i < len(sites) - 1),
            j.labels.keys() - {sites[-1]}]


def weak_indices(j, sites, b):
    return [i for i in range(len(sites) - 1)
            if len(terminal_flow(j.edges, set(sites[:i + 1]), set(sites[i + 1:]))[0]) < b]


def pad(j, sites, indices, b, label=("added",)):
    # The label of the added vertices is new: no vertex of the unpadded graph carries it.
    assert label not in j.labels.values(), "the added label already occurs"
    result = Graph(j.labels.copy(), j.edges.copy(), j.marks.copy())
    for i in indices:
        for index in range(b):
            v = ("added", i, index)
            result.labels[v] = label
            for side in range(2):
                result.edges["added", i, index, side] = sites[i + side], v
    return result


@dataclass
class Layout:
    j: Graph
    sites: list
    shores: list
    bags: list
    wires: list
    boundaries: list
    subdivided: Graph
    segments: dict
    bands: list


def layout(j, sites, left=None):
    """Build the induced bands as in old-checks/checks/bands_test.py."""
    if left is None:
        left = shores(j, sites)
    assert all(a | {x} <= b for a, b, x in zip(left, left[1:], sites))
    bags = [b - a - {x} for a, b, x in zip(left, left[1:], sites)]
    parts = [{x} for x in sites]
    parts[1:] = [part for bag, site in zip(bags, parts[1:]) for part in (bag, site)]
    position = {v: i for i, part in enumerate(parts) for v in part}
    assert set(position) == j.labels.keys() and sum(map(len, parts)) == len(position)
    wires = [[] for _ in sites]
    segments, edges = {}, {}
    labels = j.labels.copy()
    for e, (u, v) in j.edges.items():
        indices = [i for i, x in enumerate(sites)
                   if x not in (u, v) and ((u in left[i]) != (v in left[i]))]
        assert not indices or indices == list(range(indices[0], indices[-1] + 1))
        if position[u] > position[v]:
            indices.reverse()
        chain = [u]
        for i in indices:
            wire = ("wire", e, i)
            wires[i].append(wire)
            labels[wire] = ("wire",)
            chain.append(wire)
        chain.append(v)
        segments[e] = tuple((e, k) for k in range(len(chain) - 1))
        edges.update(zip(segments[e], zip(chain, chain[1:])))
    marks = {v: tuple(segments[e][0] if j.edges[e][0] == v else segments[e][-1] for e in order)
             for v, order in j.marks.items()}
    subdivided = Graph(labels, edges, marks)
    boundaries = [set(y) | {x} for x, y in zip(sites, wires)]
    bands = []
    for i, bag in enumerate(bags):
        vertices = boundaries[i] | bag | boundaries[i + 1]
        bands.append(Graph({v: label for v, label in labels.items() if v in vertices},
                           {e: ends for e, ends in edges.items() if set(ends) <= vertices},
                           {v: order for v, order in marks.items() if v in vertices}))
    assert Counter(e for band in bands for e in band.edges) == Counter(edges.keys())
    assert all(len({e for e, _ in band.edges}) == len(band.edges) for band in bands)
    for i, boundary in enumerate(boundaries):
        assert len(wires[i]) == len(cut(shore_edges(j, sites[i]), left[i]))
        for side in (i - 1, i):
            if 0 <= side < len(bands):
                band = bands[side]
                assert all(not set(ends) <= boundary for ends in band.edges.values())
                assert all(band.degrees()[v] == 1 for v in wires[i])
    return Layout(j, sites, left, bags, wires, boundaries, subdivided, segments, bands)


def wire_paths(line, i, reverse):
    """Lift Menger paths in J - x to J', then trim at the boundaries."""
    at = i + int(reverse)
    target = line.boundaries[i + int(not reverse)]
    if not line.wires[at]:
        return []
    j, sites = line.j, line.sites
    left, right = set(sites[:at]), set(sites[at + 1:])
    if reverse:
        left, right = right, left
    linkage, _ = terminal_flow(shore_edges(j, sites[at]), left, right)
    assert len(linkage) == len(line.wires[at])
    paths = []
    for path in linkage:
        start, = set(j.edges[path[0]]) & left
        route = []
        for u, e in zip(vertices_on(j.edges, start, path), path):
            seg = line.segments[e]
            route.extend(seg if j.edges[e][0] == u else reversed(seg))
        vertices = vertices_on(line.subdivided.edges, start, route)
        entry, = [k for k, v in enumerate(vertices) if v in line.wires[at]]
        finish = next(k for k in range(entry + 1, len(vertices)) if vertices[k] in target)
        trimmed = tuple(route[entry:finish])
        assert all(e in line.bands[i].edges for e in trimmed), "wire path leaves its band"
        paths.append((vertices[entry], trimmed))
    return paths


def check_wire_cut(leaving, extra, prefixes, capacity):
    assert extra.keys() <= leaving
    witnesses = set(extra)
    for path in prefixes:
        edge = next((e for e in path if e in leaving), None)
        assert edge is not None, "wire prefix misses auxiliary cut"
        witnesses.add(edge)
    assert len(witnesses) >= capacity, "wire prefixes do not supply distinct cut edges"


def auxiliary_half(band, far, wires, site, capacity, wire_routes, totals):
    """The actual two contractions and extra edges in Lemma 6.3.

    The auxiliary cut calculation follows old-checks/check_short_proof.py.
    """
    sigma, tau = ("aux", "sigma"), ("aux", "tau")
    assert capacity >= len(wires)

    def image(v):
        return tau if v in far else sigma if v in wires else v

    edges = {e: (image(u), image(v)) for e, (u, v) in band.edges.items()
             if image(u) != image(v)}
    extra = {("aux", j): (sigma, site) for j in range(capacity - len(wires))}
    edges.update(extra)
    assert len(cut(edges, {sigma})) == len(cut(edges, {tau})) == capacity
    prefixes = []
    for start, path in wire_routes:
        vertices = vertices_on(band.edges, start, path)
        stop = next(j for j, v in enumerate(vertices) if v in far)
        prefix = path[:stop]
        assert vertices_on(edges, sigma, prefix)[-1] == tau
        prefixes.append(prefix)
    inner = [v for v in band.labels if v not in far and v not in wires]
    if len(inner) <= 8:
        for side in subsets(inner):
            leaving = cut(edges, side | {sigma})
            if site not in side:
                check_wire_cut(leaving, extra, prefixes, capacity)
                totals["auxiliary cuts counted by wire prefixes"] += 1
            assert len(leaving) >= capacity
            totals["auxiliary cuts enumerated"] += 1
    paths = max_paths(edges, sigma, tau)
    assert len(paths) == capacity and all(path for path in paths)
    halves = {}
    for path in paths:
        real = tuple(e for e in path if e not in extra)
        assert real and real == path[int(path[0] in extra):]
        start = site if path[0] in extra else next(v for v in band.edges[real[0]] if v in wires)
        halves[real[-1]] = start, real
    assert len(halves) == capacity
    assert {start for start, _ in halves.values()} - {site} == set(wires)
    totals["auxiliary graphs without wires"] += not wires
    totals["auxiliary graphs"] += 1
    return halves


@dataclass
class Crossing:
    vertices: list
    edges: tuple


@dataclass
class Packing:
    left: set
    right: set
    cut: set
    paths: list
    by_cut: dict


def pack(line, i, totals, left=None):
    band = line.bands[i]
    left_bd, right_bd = line.boundaries[i:i + 2]
    flow, smallest = terminal_flow(band.edges, left_bd, right_bd)
    capacity = len(flow)
    if left is None:
        left = smallest
    right = band.labels.keys() - left
    crossing = cut(band.edges, left)
    assert left_bd <= left and right_bd <= right and len(crossing) == capacity
    halves = []
    for reverse, far, target in ((False, right, right_bd), (True, left, left_bd)):
        at = i + int(reverse)
        wires = line.wires[at]
        wire_routes = wire_paths(line, i, reverse)
        assert Counter(start for start, _ in wire_routes) == Counter(wires), "missing or repeated wire start"
        used = set()
        for start, path in wire_routes:
            vertices = vertices_on(band.edges, start, path)
            assert path and set(vertices[1:-1]) <= line.bags[i] and vertices[-1] in target
            assert len(vertices) == len(set(vertices)) and not used.intersection(path)
            used.update(path)
            totals["wire paths"] += 1
        halves.append(auxiliary_half(band, far, wires, line.sites[at], capacity, wire_routes, totals))
    first, second = halves
    assert first.keys() == second.keys() == crossing
    paths, by_cut, used = [], {}, set()
    for e in band.edges:
        if e not in crossing:
            continue
        start, prefix = first[e]
        end, suffix = second[e]
        route = (*prefix, *reversed(suffix[:-1]))
        vertices = vertices_on(band.edges, start, route)
        assert start in left_bd and vertices[-1] == end and end in right_bd
        assert len(set(vertices)) == len(vertices)
        assert not used.intersection(route)
        used.update(route)
        at = route.index(e)
        assert set(vertices[:at + 1]) <= left and set(vertices[at + 1:]) <= right
        assert {f for f in route if f in crossing} == {e}
        by_cut[e] = len(paths)
        paths.append(Crossing(vertices, route))
    for wire in (*line.wires[i], *line.wires[i + 1]):
        assert sum(wire in (path.vertices[0], path.vertices[-1]) for path in paths) == 1
    totals["packing paths"] += len(paths)
    totals["bands"] += 1
    return Packing(left, right, crossing, paths, by_cut)


def verify_capacity(line, i, b, rng, totals):
    """Project the cut in J' to J edge by edge, including multiplicities."""
    bag_order = [v for v in line.j.labels if v in line.bags[i]]
    if len(bag_order) <= 8:
        choices = subsets(bag_order)
        totals["exhaustive bands"] += 1
    else:
        choices = [set(), set(bag_order)]
        choices.extend({v for v in bag_order if rng.getrandbits(1)} for _ in range(62))
        totals["sampled bands"] += 1
    before = set().union(*(band.labels.keys() for band in line.bands[:i]))
    for choice in choices:
        side = line.boundaries[i] | choice
        u_prime = before | side
        u = line.shores[i] | {line.sites[i]} | choice
        assert u_prime & line.j.labels.keys() == u
        assert u & set(line.sites) == set(line.sites[:i + 1])
        segment_cut = cut(line.bands[i].edges, side)
        assert segment_cut == cut(line.subdivided.edges, u_prime)
        assert Counter(e for e, _ in segment_cut) == Counter(cut(line.j.edges, u))
        assert len(segment_cut) >= b
        totals["capacity shores checked"] += 1


def full_wire_packing_exists(band, left, right, wires_left, wires_right):
    """Test full wire coverage independently with a min-cost maximum flow."""
    d = nx.DiGraph()
    source, sink = ("control", "source"), ("control", "sink")
    d.add_nodes_from((source, sink))
    for e, (u, v) in band.edges.items():
        enter, leave = ("enter", e), ("leave", e)
        d.add_edge(enter, leave, capacity=1, weight=0)
        for a in (u, v):
            d.add_edge(a, enter, capacity=1, weight=0)
            d.add_edge(leave, a, capacity=1, weight=0)
    for v in band.labels:
        if v in left:
            d.add_edge(source, v, capacity=1 if v in wires_left else len(band.edges),
                       weight=-int(v in wires_left))
        if v in right:
            d.add_edge(v, sink, capacity=1 if v in wires_right else len(band.edges),
                       weight=-int(v in wires_right))
    flow = nx.max_flow_min_cost(d, source, sink)
    used = sum(flow[source][v] for v in wires_left) + sum(flow[v][sink] for v in wires_right)
    return used == len(wires_left) + len(wires_right)


LINE_SEED = 6103


def random_lines(totals):
    rng = random.Random(LINE_SEED)
    for padded in (False, True):
        while totals["padded" if padded else "unpadded"] < 60:
            totals["generated"] += 1
            w = rng.choice((2, 3, 4))
            b, h = 2 * w, 8 * w
            n = rng.randint(3, 6)
            others = rng.randint(1, 5)
            sites = list(range(n))
            vertices = list(range(n + others))
            gap = rng.randrange(n - 1)
            pairs = []
            # The random adjacent backbone and sparse off-backbone edges
            # follow the generator in old-checks/checks/bands_test.py.
            for i in range(n - 1):
                count = rng.randint(0, b - 2) if padded and i == gap else rng.randint(b, h + 2)
                pairs.extend([(i, i + 1)] * count)
            for u, v in combinations(vertices, 2):
                if rng.random() < 0.21:
                    pairs.extend([(u, v)] * rng.choice((1, 1, 2, 3)))
            base = graph(vertices, pairs)
            # Give each designated site enough degree through private low leaves.
            for x, degree in base.degrees().items():
                if x in sites and degree < h:
                    leaf = ("private", x)
                    base.labels[leaf] = 0
                    for k in range(h - degree):
                        base.edges["private", x, k] = x, leaf
            left = shores(base, sites)
            if any(len(cut(shore_edges(base, x), left[i])) >= w for i, x in enumerate(sites)):
                continue
            weak = weak_indices(base, sites, b)
            if bool(weak) != padded:
                continue
            j = pad(base, sites, weak, b) if padded else base
            if [x for x, degree in j.degrees().items() if degree >= h] != sites:
                continue
            assert not weak_indices(j, sites, b)
            totals["padded" if padded else "unpadded"] += 1
            totals["weak indices padded"] += len(weak)
            totals["added vertices"] += b * len(weak)
            yield j, sites, w, b
