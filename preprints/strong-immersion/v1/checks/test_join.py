"""Build pieces, join their certified witnesses, and suppress wires."""

from collections import Counter
import random

from checker import Graph, check_trails, expect_rejection, verify
from colours import colour, trails
from common import erase_cycles, identity, split, vertices_on
from lines import Crossing, Packing, layout, pack, weak_indices


def piece(line, i, packing, colours, side):
    band = line.bands[i]
    if side == "band":
        keep = band.labels.keys()
        cut_edges = set()
        names = {line.sites[i]: "left", line.sites[i + 1]: "right"}
    else:
        keep = packing.left if side == "left" else packing.right
        cut_edges = packing.cut
        at = i if side == "left" else i + 1
        names = {line.sites[at]: side}
    labels = {v: label for v, label in band.labels.items() if v in keep}
    for at, name in ((i, "left"), (i + 1, "right")):
        for v in line.wires[at]:
            if v in keep:
                labels[v] = ("wire", name, colours[v])
    edges = {}
    for e, (u, v) in band.edges.items():
        if e in cut_edges:
            stub = ("cut stub", e)
            labels[stub] = ("cut stub", colours[e])
            edges[e] = (u, stub) if u in keep else (stub, v)
        elif u in keep and v in keep:
            edges[e] = u, v
    marks = {v: order for v, order in band.marks.items() if v in keep}
    return split(Graph(labels, edges, marks), names)


def cut_colours(packings, labels, wire_colours):
    result = wire_colours.copy()
    for packing, assigned in zip(packings, labels):
        result.update({e: assigned[j] for e, j in packing.by_cut.items()})
    return result


def compare_piece(source, target, original_map, full_routes):
    """Choose constructed paths in a piece, then read the stubs as their ends."""
    routes = {e: tuple(f for f in full_routes[e] if f in target.edges) for e in source.edges}
    mapping = {v: original_map[v] for v in source.labels if v in original_map}
    # All template edges are stored left-to-right. Split and cut stubs
    # retain that orientation on their edge.
    for e, (u, v) in source.edges.items():
        for end, f, index in ((u, routes[e][0], 0), (v, routes[e][-1], 1)):
            if end not in original_map:
                assert source.labels[end][0] in {"stub", "cut stub"}
                mapping[end] = target.edges[f][index]
    verify(source, target, mapping, routes)
    return routes


def join_band(source, packing, alpha, beta, first, last, host_packings, host_labels,
              host_trails, colours, counts):
    routes = {}
    free = {j: iter(path.edges for path, c in zip(host_packings[j].paths, host_labels[j])
                    if c is None) for j in range(first + 1, last)}
    for e, (u, v) in source.edges.items():
        if e not in packing.cut:
            routes[e] = alpha[e] if u in packing.left else beta[e]
            continue
        assert u in packing.left and v in packing.right
        f, g = alpha[e][-1], beta[e][0]
        c = colours[e]
        if c is not None:
            trail = host_trails[c]
            assert trail.index(f) < trail.index(g)
            middle = trail[trail.index(f) + 1:trail.index(g)]
            counts["coloured splices"] += 1
        else:
            p, q = (host_packings[i].paths[host_packings[i].by_cut[key]].edges
                    for i, key in ((first, f), (last, g)))
            middle = p[p.index(f) + 1:]
            for j in range(first + 1, last):
                middle += next(free[j])
                counts["intermediate ordinary paths"] += 1
            middle += q[:q.index(g)]
            counts["ordinary splices"] += 1
        counts["nonempty connectors"] += bool(middle)
        routes[e] = (*alpha[e], *middle, *beta[e])
    return routes


def joined_ends(band, alpha, beta):
    return {e: ((alpha[e] if e in alpha else beta[e])[0],
                (beta[e] if e in beta else alpha[e])[-1]) for e in band.edges}


def template(widths, rng, host):
    """A bypass across the whole line and local tracks copied in each band."""
    sites = list(range(len(widths) + 1))
    j = Graph({v: ("site",) for v in sites}, {"bypass": (sites[0], sites[-1])})
    tracks, sides = [], []
    for i, width in enumerate(widths):
        band_tracks, include = {}, set()
        for lane in range(width):
            # Two tracks have retained bag vertices with prescribed orders.
            if lane < 2:
                left, right = ("bag", i, lane, 0), ("bag", i, lane, 1)
                j.labels[left], j.labels[right] = ("bag", lane, 0), ("bag", lane, 1)
                bases = [sites[i], left, right, sites[i + 1]]
            else:
                bases = [sites[i], sites[i + 1]]
            for stage, (u, v) in enumerate(zip(bases, bases[1:])):
                vertices = [u]
                crosses = lane >= 2 or stage == 1
                if host and (crosses or rng.randrange(2)):
                    for t in range(2 if crosses else 1):
                        z = ("extra", i, lane, stage, t)
                        vertices.append(z)
                        j.labels[z] = ("extra",)
                        if (crosses and t == 0) or (not crosses and stage == 0):
                            include.add(z)
                vertices.append(v)
                es = tuple((i, lane, stage, t) for t in range(len(vertices) - 1))
                band_tracks[lane, stage] = es
                j.edges.update(zip(es, zip(vertices, vertices[1:])))
            if lane < 2:
                include.add(left)
                j.marks[left] = (band_tracks[lane, 0][-1], band_tracks[lane, 1][0])
                j.marks[right] = (band_tracks[lane, 2][0], band_tracks[lane, 1][-1])
        sides.append(include)
        tracks.append(band_tracks)
    line = layout(j, sites)
    assert not weak_indices(j, sites, 4)
    assert [v for v, d in j.degrees().items() if d >= 16] == sites
    assert all(len(wires) < 2 for wires in line.wires)
    packings = [pack(line, i, Counter(), left=line.boundaries[i] | chosen)
                for i, chosen in enumerate(sides)]
    labels, wires = colour(line, packings, 4)
    return line, tracks, packings, labels, cut_colours(packings, labels, wires), trails(
        line, packings, labels, wires, 4)


def template_mapping(source, host, i, j, vertices):
    boundary = {source.sites[i + offset]: host.sites[j + offset] for offset in (0, 1)}
    for offset in (0, 1):
        for v in source.wires[i + offset]:
            if v in vertices:
                boundary[v] = host.wires[j + offset][0]
    return {v: boundary[v] if v in boundary else ("bag", j, *v[2:]) for v in vertices}


def template_routes(source, host, source_tracks, host_tracks, i, j, swap=None):
    bypass, = [e for e in host.bands[j].edges if e[0] == "bypass"]
    routes = {e: (bypass,) for e in source.bands[i].edges if e[0] == "bypass"}
    for (lane, stage), (e,) in source_tracks[i].items():
        target = swap.get(lane, lane) if swap else lane
        routes[e, 0] = tuple(seg for f in host_tracks[j][target, stage]
                             for seg in host.segments[f])
    return routes


def suppress(source, host, mapping, routes):
    original_map = {v: mapping[v] for v in source.j.labels}
    walks = {e: tuple(f for seg in chain for f in routes[seg])
             for e, chain in source.segments.items()}
    ends = {e: (routes[chain[0]][0], routes[chain[-1]][-1])
            for e, chain in source.segments.items()}
    check_trails(source.j, host.subdivided, original_map, walks, ends)
    collapsed_walks = {}
    for e, walk in walks.items():
        collapsed = []
        i = 0
        while i < len(walk):
            edge, _ = walk[i]
            chain = host.segments[edge]
            traversed = walk[i:i + len(chain)]
            assert traversed in (chain, tuple(reversed(chain)))
            collapsed.append(edge)
            i += len(chain)
        collapsed_walks[e] = tuple(collapsed)
    collapsed_ends = {e: (first[0], last[0]) for e, (first, last) in ends.items()}
    check_trails(source.j, host.j, original_map, collapsed_walks, collapsed_ends)
    result = {e: erase_cycles(host.j.edges, original_map[u], collapsed_walks[e])
              for e, (u, _) in source.j.edges.items()}
    assert all((path[0], path[-1]) == collapsed_ends[e] for e, path in result.items())
    return original_map, result


def attempt(rng, totals, lengths):
    widths = [rng.randint(16, 20) for _ in lengths]
    host_widths, offsets = [], [0]
    for width, length in zip(widths, lengths):
        host_widths.extend(width + rng.randrange(3) for _ in range(length))
        offsets.append(len(host_widths))
    source, st, sp, sc, source_colours, _ = template(widths, rng, host=False)
    host, ht, hp, hc, host_colours, host_trails = template(host_widths, rng, host=True)
    combined_map, combined_routes = {}, {}
    for i, (start, stop) in enumerate(zip(offsets, offsets[1:])):
        last = stop - 1
        bucket = ("single-band intervals", "length 2 intervals", "length 3+ intervals")
        totals[bucket[min(3, stop - start) - 1]] += 1
        assert all(len(hp[j].cut) - 4 >= len(sp[i].cut) - 4 for j in range(start, stop))
        p, q = source.bands[i], host.bands[start]
        left_map = template_mapping(source, host, i, start, sp[i].left)
        right_map = template_mapping(source, host, i, last, sp[i].right)
        mapping = {v: left_map[v] if v in sp[i].left else right_map[v] for v in p.labels}
        full_first = template_routes(source, host, st, ht, i, start)
        full_last = template_routes(source, host, st, ht, i, last)
        left_src = piece(source, i, sp[i], source_colours, "left")
        right_src = piece(source, i, sp[i], source_colours, "right")
        left_dst = piece(host, start, hp[start], host_colours, "left")
        right_dst = piece(host, last, hp[last], host_colours, "right")
        alpha = compare_piece(left_src, left_dst, left_map, full_first)
        beta = compare_piece(right_src, right_dst, right_map, full_last)
        totals["half-piece comparisons"] += 2
        if start == last:
            band_src = piece(source, i, sp[i], source_colours, "band")
            band_dst = piece(host, start, hp[start], host_colours, "band")
            routes = compare_piece(band_src, band_dst, mapping, full_first)
            check_trails(p, q, mapping, routes, joined_ends(p, full_first, {}))
            verify(p, q, mapping, routes)
            totals["band-piece comparisons"] += 1

            a, b = 6, 7
            swapped = template_routes(source, host, st, ht, i, start, {a: b, b: a})
            bad_beta = compare_piece(right_src, right_dst, right_map, swapped)
            false_routes = {e: (*alpha[e], *bad_beta[e][1:]) if e in sp[i].cut else
                            alpha[e] if e in alpha else bad_beta[e] for e in p.edges}
            assert alpha[st[i][a, 0][0], 0][-1] != bad_beta[st[i][a, 0][0], 0][0]
            expect_rejection(p, q, mapping, false_routes, "route does not walk", check=check_trails)
            totals["inconsistent ordinary edges rejected"] += 1
        else:
            routes = join_band(p, sp[i], alpha, beta, start, last, hp, hc,
                               host_trails, source_colours, totals)
            ends = joined_ends(p, alpha, beta)
            check_trails(p, host.subdivided, mapping, routes, ends)
            routes = {e: erase_cycles(host.subdivided.edges, mapping[u], routes[e])
                      for e, (u, _) in p.edges.items()}
            assert all((path[0], path[-1]) == ends[e] for e, path in routes.items())
            verify(p, host.subdivided, mapping, routes)
        assert all(combined_map[v] == mapping[v] for v in combined_map.keys() & mapping.keys())
        assert not combined_routes.keys() & routes.keys()
        combined_map.update(mapping)
        combined_routes.update(routes)
    verify(source.subdivided, host.subdivided, combined_map, combined_routes)
    mapping, routes = suppress(source, host, combined_map, combined_routes)
    verify(source.j, host.j, mapping, routes)


def repeated_crossing_control(totals):
    # With S={x,s} the first host cut has 11 edges. A full minimum-cut
    # packing routes f, back and out on distinct paths. Replace those
    # three paths by the single x-t-s-u-y path in a partial packing.
    p = Graph({0: ("site",), 1: ("site",), "s": ("bag",)},
              {**{e: (0, 1) for e in range(8)}, "leaf": (0, "s")})
    q = Graph({0: ("site",), 1: ("site",), 2: ("site",), "s": ("bag",),
               "t": ("extra",), "u": ("extra",)},
              {**{("left", e): (0, 1) for e in range(8)},
               "f": (0, "t"), "back": ("t", "s"), "out": ("s", "u"),
               "s0": (0, "s"), "s1": (0, "s"), "t0": ("t", 1), "t1": ("t", 1),
               "u0": ("u", 1), **{("right", e): (1, 2) for e in range(8)}})
    src, dst = layout(p, [0, 1]), layout(q, [0, 1, 2])
    sp = pack(src, 0, Counter(), left={0, "s"})
    hp = [pack(dst, 0, Counter(), left={0, "s"}), pack(dst, 1, Counter())]
    assert len(hp[0].cut) == 11
    sl, sw = colour(src, [sp], 2)
    hl, hw = colour(dst, hp, 2)
    sc, hc = cut_colours([sp], sl, sw), cut_colours(hp, hl, hw)
    forward = {(e, 0): ((("left", e), 0),) for e in range(7)}
    forward[7, 0] = (("f", 0),)
    forward["leaf", 0] = (("s0", 0),)
    backward = {(e, 0): ((("right", e), 0),) for e in range(8)}
    alpha = compare_piece(piece(src, 0, sp, sc, "left"), piece(dst, 0, hp[0], hc, "left"),
                          {0: 0, "s": "s"}, forward)
    beta = compare_piece(piece(src, 0, sp, sc, "right"), piece(dst, 1, hp[1], hc, "right"),
                         {1: 2}, backward)
    mapping = {0: 0, 1: 2, "s": "s"}
    whole = trails(dst, hp, hl, hw, 2)
    original = join_band(src.bands[0], sp, alpha, beta, 0, 1, hp, hl, whole, sc, Counter())
    check_trails(src.subdivided, dst.subdivided, mapping, original,
                 joined_ends(src.bands[0], alpha, beta))
    verify(src.subdivided, dst.subdivided, mapping, original)
    trail_controls(src.subdivided, dst.subdivided, mapping, original, totals)

    edges = tuple((e, 0) for e in ("f", "back", "out", "u0"))
    crossing = Crossing(vertices_on(dst.bands[0].edges, 0, edges), edges)
    assert len(set(crossing.vertices)) == len(crossing.vertices)
    assert len(set(edges) & hp[0].cut) == 3
    retained = [path for path in hp[0].paths if not set(path.edges).intersection(edges)]
    retained.append(crossing)
    used = [e for path in retained for e in path.edges]
    assert len(used) == len(set(used))
    by_cut = {e: next(j for j, path in enumerate(retained) if e in path.edges)
              for e in hp[0].cut}
    bad = Packing(hp[0].left, hp[0].right, hp[0].cut, retained, by_cut)
    witness = join_band(src.bands[0], sp, alpha, beta, 0, 1, [bad, hp[1]], hl, whole,
                        sc, Counter())
    assert "s" in vertices_on(dst.subdivided.edges, 0, witness[7, 0])[1:-1]
    expect_rejection(src.subdivided, dst.subdivided, mapping, witness, "branch vertex inside route",
                     check=check_trails)
    totals["multiple-crossing trails rejected"] += 1


def trail_controls(source, host, mapping, routes, totals):
    e, f = (0, 0), (1, 0)
    route = routes[e]
    start = mapping[source.edges[e][0]]
    repeated = {**routes, e: (route[0], route[0], *route)}
    assert erase_cycles(host.edges, start, repeated[e]) == route
    expect_rejection(source, host, mapping, repeated, "host edge reused", check=check_trails)
    totals["splice backtracks rejected"] += 1

    image = mapping["s"]
    detour = Graph(host.labels, {**host.edges, "out": (start, image), "back": (image, start)})
    revisited = {**routes, e: ("out", "back", *route)}
    assert erase_cycles(detour.edges, start, revisited[e]) == route
    expect_rejection(source, detour, mapping, revisited, "branch vertex inside route",
                     check=check_trails)
    totals["splice image visits rejected"] += 1

    a, b = "detour a", "detour b"
    overlap_host = Graph({**host.labels, a: 0, b: 0},
                         {**host.edges, "shared": (a, b),
                          **{(key, "out"): (1, a) for key in (e, f)},
                          **{(key, "back"): (b, 1) for key in (e, f)}})
    overlap = routes.copy()
    for key in e, f:
        first, last = routes[key]
        overlap[key] = (first, (key, "out"), "shared", (key, "back"), last)
        assert erase_cycles(overlap_host.edges, start, overlap[key]) == routes[key]
    expect_rejection(source, overlap_host, mapping, overlap, "host edge reused", check=check_trails)
    totals["splice overlaps rejected"] += 1


def main():
    seed, samples = 6509, 24
    rng = random.Random(seed)
    totals = Counter()
    for _ in range(samples):
        lengths = [1, 2, rng.randint(3, 5)]
        rng.shuffle(lengths)
        attempt(rng, totals, lengths)
    repeated_crossing_control(totals)
    print(f"join seed {seed}: {samples} line pairs")
    for key in ("single-band intervals", "length 2 intervals", "length 3+ intervals",
                "band-piece comparisons", "half-piece comparisons", "coloured splices",
                "ordinary splices", "nonempty connectors", "intermediate ordinary paths",
                "inconsistent ordinary edges rejected", "multiple-crossing trails rejected",
                "splice backtracks rejected", "splice image visits rejected", "splice overlaps rejected"):
        print(f"{key}: {totals[key]}")


if __name__ == "__main__":
    main()
