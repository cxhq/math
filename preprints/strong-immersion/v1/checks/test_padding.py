"""Pad after splitting A, then restrict and identify stubs."""

from collections import Counter
import random
from unittest import TestCase

from checker import Graph, expect_rejection, verify
from common import cut, identity, split, transport_marks, vertices_on
from lines import pad, shore_edges, shores, terminal_flow, weak_indices


def assert_line(j, sites, w, h):
    assert [v for v, degree in j.degrees().items() if degree >= h] == sites
    assert all(len(cut(shore_edges(j, x), side)) < w for x, side in zip(sites, shores(j, sites)))
    assert not weak_indices(j, sites, 2 * w)


def structure(p, sites, names, w, h):
    terminals = set(sites) | names.keys()
    assert {v for v, degree in p.degrees().items() if degree >= h} == terminals
    for v in (*sites[1:], *names):
        assert len(terminal_flow(p.edges, {sites[0]}, {v})[0]) >= h
    # The weak indices in the paper refer to G-A. Splitting only adds
    # leaves to G-A, so the two tests for weakness must agree.
    outside = Graph({v: label for v, label in p.labels.items() if v not in names},
                    {e: (u, v) for e, (u, v) in p.edges.items() if u not in names and v not in names})
    indices = weak_indices(outside, sites, 2 * w)
    split_graph = split(p, names)
    assert weak_indices(split_graph, sites, 2 * w) == indices
    return split_graph, indices


def split_mapping(original, host_split, source_split, mapping, routes):
    result = {v: mapping[v] for v in source_split.labels if v in mapping}
    for e, ends in source_split.edges.items():
        for i, v in enumerate(ends):
            if v not in original.labels:
                f = routes[e][0] if i == 0 else routes[e][-1]
                target, = [a for a in host_split.edges[f]
                           if host_split.labels[a] == source_split.labels[v]]
                result[v] = target
    return result


def restrict(source, vertex_map, routes):
    """Keep the original split vertices and edge routes after deletion."""
    return ({v: vertex_map[v] for v in source.labels},
            {e: routes[e] for e in source.edges})


def check_padding_avoidance(source, host, added, mapping, routes):
    for e, (u, _) in source.edges.items():
        visited = vertices_on(host.edges, mapping[u], routes[e])
        assert not added.intersection(visited), "ordinary route visits an added host vertex"


def instance(rng, totals, w):
    b, h = 2 * w, 8 * w
    n = rng.randint(2, 5)
    sites = list(range(n))
    names = {("A", i): i for i in range(rng.randint(1, 2))}
    first_a = next(iter(names))
    weak = set(rng.sample(range(n - 1), rng.randint(1, n - 1)))
    p = Graph({v: ("original", v) for v in (*sites, *names, "marked")}, {})
    for i in range(n - 1):
        m = rng.randrange(b) if i in weak else rng.randint(b, b + 3)
        p.edges.update({("site", i, e): (i, i + 1) for e in range(m)})
    for x in sites:
        p.edges.update({("to A", x, e): (x, first_a) for e in range(h)})
    if len(names) == 2:
        second_a = tuple(names)[1]
        p.edges.update({("A to A", e): (first_a, second_a) for e in range(h)})
    p.edges["marked 0"] = ("marked", sites[0])
    p.edges["marked 1"] = (first_a, "marked")
    p.marks["marked"] = ("marked 1", "marked 0")

    labels, edges, routes = p.labels.copy(), {}, {}
    for e, (u, v) in p.edges.items():
        reverse = rng.randrange(2)
        left, right = (v, u) if reverse else (u, v)
        chain = [left]
        if rng.randrange(3) == 0:
            extra = ("subdivided", e)
            chain.append(extra)
            labels[extra] = ("extra",)
        chain.append(right)
        ids = tuple((e, k) for k in range(len(chain) - 1))
        edges.update(zip(ids, zip(chain, chain[1:])))
        routes[e] = ids[::-1] if reverse else ids
    for i in range(n - 1):
        if i not in weak:
            edges["extra edge", i] = i, i + 1
    q = Graph(labels, edges)
    transport_marks(p, q, identity(p.labels), routes)
    ps, pi = structure(p, sites, names, w, h)
    qs, qi = structure(q, sites, names, w, h)
    assert set(pi) == set(qi) == weak
    pp, qq = pad(ps, sites, pi, b), pad(qs, sites, qi, b)
    assert_line(pp, sites, w, h)
    assert_line(qq, sites, w, h)

    image = split_mapping(p, qs, ps, identity(p.labels), routes)
    padded_routes = routes.copy()
    for i in pi:
        perm = list(range(b))
        rng.shuffle(perm)
        for k, target in enumerate(perm):
            image["added", i, k] = ("added", i, target)
            for side in range(2):
                padded_routes["added", i, k, side] = (("added", i, target, side),)
    verify(pp, qq, image, padded_routes)
    source_added = pp.labels.keys() - ps.labels.keys()
    host_added = qq.labels.keys() - qs.labels.keys()
    assert {image[v] for v in source_added} == host_added
    added_edges = pp.edges.keys() - ps.edges.keys()
    assert len(added_edges) == 2 * len(source_added)
    check_padding_avoidance(ps, qq, host_added, image, padded_routes)
    split_map, split_routes = restrict(ps, image, padded_routes)
    verify(ps, qs, split_map, split_routes)
    unsplit_map = {v: v if v in names else split_map[v] for v in p.labels}
    verify(p, q, unsplit_map, split_routes)
    totals["weak indices in each graph"] += len(pi)
    totals["added vertices in each graph"] += b * len(pi)
    totals["routes at added vertices checked"] += len(added_edges)
    totals["ordinary routes checked before deletion"] += len(ps.edges)
    totals["two-name pairs"] += len(names) == 2
    totals["edges with two stubs in the source"] += sum(u in names and v in names
                                                       for u, v in p.edges.values())


def control():
    sites, names, h, w = [0, 1], {"A": "A"}, 8, 1
    edges = {(v, k): (v, "A") for v in sites for k in range(h)}
    p = Graph({v: ("original", v) for v in (*sites, *names)},
              {**edges, "direct": (0, 1), "uses added": (0, 1)})
    q = Graph(p.labels.copy(), {**edges, "direct": (0, 1)})
    ps, pi = structure(p, sites, names, w, h)
    qs, qi = structure(q, sites, names, w, h)
    assert pi == [] and qi == [0]
    pp, qq = pad(ps, sites, pi, 2 * w), pad(qs, sites, qi, 2 * w)
    assert_line(pp, sites, w, h)
    assert_line(qq, sites, w, h)
    routes = {e: (e,) for e in qs.edges}
    routes["uses added"] = (("added", 0, 0, 0), ("added", 0, 0, 1))
    mapping = identity(pp.labels)
    verify(pp, qq, mapping, routes)
    with TestCase().assertRaisesRegex(AssertionError, "ordinary route visits an added host vertex"):
        check_padding_avoidance(ps, qq, qq.labels.keys() - qs.labels.keys(), mapping, routes)
    deleted = ("added", 0, 0)
    assert deleted not in mapping.values() and deleted not in qs.labels
    assert all(deleted in qq.edges[e] for e in routes["uses added"])
    split_map, split_routes = restrict(ps, mapping, routes)
    expect_rejection(ps, qs, split_map, split_routes, "unknown host edge")
    return 1


def main():
    seed, samples = 5407, 64
    rng = random.Random(seed)
    totals = Counter()
    for i in range(samples):
        instance(rng, totals, 1 + i % 3)
    print(f"padding seed {seed}: {samples} padded, {samples} restricted, and "
          f"{samples} unsplit comparisons")
    for key in ("weak indices in each graph", "added vertices in each graph",
                "routes at added vertices checked", "ordinary routes checked before deletion",
                "two-name pairs", "edges with two stubs in the source"):
        print(f"{key}: {totals[key]}")
    print(f"unequal-padding deletions rejected: {control()}")


if __name__ == "__main__":
    main()
