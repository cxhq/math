"""Section 4.1 with edge identities preserved in all contractions."""

from collections import Counter
from operator import le
import random

from checker import Graph, check_trails, expect_rejection, verify
from common import consolidate, cut, erase_cycles, identity, transport_marks, vertices_on


def limb(original, group, root, order):
    return consolidate(original, {root: original.labels.keys() - group},
                       marks={root: tuple(order)})


def torso(original, groups, orders):
    for port, group in groups.items():
        assert cut(original.edges, group) == set(orders[port])
    return consolidate(original, groups, marks=orders)


def assemble(pattern, host, small_groups, big_groups, small_torso, big_torso,
             torso_map, torso_routes, limb_maps, limb_routes, grounding):
    where = {v: port for port, group in small_groups.items() for v in group}
    mapping = {v: torso_map[v] if v not in where else limb_maps[where[v]][v]
               for v in pattern.labels}
    trails = {}
    counts = Counter()
    for e, (u, v) in pattern.edges.items():
        left, right = where.get(u), where.get(v)
        if left is not None and left == right:
            trails[e] = limb_routes[left][e]
            continue
        central = torso_routes[e]
        walk = vertices_on(big_torso.edges, torso_map[small_torso.edges[e][0]], central)
        trail = []
        if left is not None:
            attachment = limb_routes[left][e][1:]
            counts["zero attachments"] += not attachment
            trail.extend(reversed(attachment))
        for i, f in enumerate(central):
            trail.append(f)
            port = walk[i + 1]
            if i + 1 < len(central) and port in big_groups:
                trail.extend(grounding[port][f])
                trail.extend(reversed(grounding[port][central[i + 1]]))
                counts["unmatched port passages"] += 1
        if right is not None:
            attachment = limb_routes[right][e][1:]
            counts["zero attachments"] += not attachment
            trail.extend(attachment)
        counts["two-ended attachments"] += left is not None and right is not None
        trails[e] = tuple(trail)
    return mapping, trails, counts


def prescribed_ends(pattern, groups, torso_routes, limb_routes):
    where = {v: port for port, group in groups.items() for v in group}
    ends = {}
    for e, (u, v) in pattern.edges.items():
        left, right = where.get(u), where.get(v)
        if left is not None and left == right:
            route = limb_routes[left][e]
            ends[e] = route[0], route[-1]
        else:
            first = torso_routes[e][0] if left is None else limb_routes[left][e][-1]
            last = torso_routes[e][-1] if right is None else limb_routes[right][e][-1]
            ends[e] = first, last
    return ends


def trail_controls(p, q, mapping, trails, edge, totals):
    route = trails[edge]
    u, _ = p.edges[edge]
    start = mapping[u]
    repeated = {**trails, edge: (route[0], route[0], *route)}
    expect_rejection(p, q, mapping, repeated, "host edge reused", check=check_trails)
    assert erase_cycles(q.edges, start, repeated[edge]) == route
    totals["backtracks rejected"] += 1

    extra = "control vertex"
    detour = Graph({**q.labels, extra: 0},
                   {**q.edges, "out": (start, extra), "back": (extra, start)}, q.marks)
    revisited = {**trails, edge: ("out", "back", *route)}
    expect_rejection(p, detour, mapping, revisited, "branch vertex inside route",
                     check=check_trails)
    assert erase_cycles(detour.edges, start, revisited[edge]) == route
    totals["image revisits rejected"] += 1


def instance(k, rng, totals, controls):
    groups = {"L": {"a"}, "R": {"b"}}
    vertices = ["a", "b", "outside", "leaf"]
    edges, crossings = {"outside": ("outside", "leaf")}, []
    for i in range(k):
        u, v = ("a", "b") if i == 0 else (("u", i), ("v", i))
        if i:
            vertices.extend((u, v))
            groups["L"].add(u)
            groups["R"].add(v)
            edges["a", i] = ("a", u)
            edges["b", i] = ("b", v)
        e = ("cut", i)
        edges[e] = (u, v) if rng.randrange(2) else (v, u)
        crossings.append(e)
    p = Graph(dict.fromkeys(vertices, 0), edges, {"outside": ("outside",)})
    if k > 1:
        p.marks["u", 1] = (("a", 1), crossings[1])

    original_orders = {}
    for port in groups:
        order = crossings.copy()
        rng.shuffle(order)
        if k > 1 and order == crossings:
            order = order[1:] + order[:1]
        original_orders[port] = tuple(order)

    pi = {"L": "R", "R": "L"}
    image = {v: ("image", v) for v in vertices}
    big_groups = {pi[port]: {image[v] for v in group} for port, group in groups.items()}
    new_labels = dict.fromkeys(image.values(), 1)
    where = {v: pi[port] for port, group in groups.items() for v in group}
    host_edges, routes = {}, {}
    grounded = {}
    passages = {}
    if k >= 2:
        passages[crossings[1]] = ("U", "V")
    if k == 4:
        passages[crossings[2]] = ("U",)
    unmatched = dict.fromkeys(port for ports in passages.values() for port in ports)
    for port in unmatched:
        center = ("ground", port)
        new_labels[center] = 0
        big_groups[port] = {center}

    def add_path(key, chain):
        ids = tuple((key, j) for j in range(len(chain) - 1))
        host_edges.update(zip(ids, zip(chain, chain[1:])))
        return ids

    def add_vertex(v, port=None):
        new_labels[v] = 0
        if port is not None:
            big_groups[port].add(v)
        return v

    for e, (u, v) in edges.items():
        chain = [image[u]]
        if e in crossings:
            if e != crossings[0] or (k > 1 and u == "b"):
                chain.append(add_vertex(("end", e, 0), where[u]))
            via = passages.get(e, ())
            for port in via:
                chain.extend((add_vertex(("arm", port, e, 0), port),
                              add_vertex(("arm", port, e, 1), port),
                              ("ground", port),
                              add_vertex(("arm", port, e, 2), port),
                              add_vertex(("arm", port, e, 3), port)))
            if e != crossings[0] and not via:
                chain.append(add_vertex(("middle", e)))
            if e != crossings[0] or (k > 1 and v == "b"):
                chain.append(add_vertex(("end", e, 1), where[v]))
        elif e == "outside" or rng.randrange(2):
            chain.append(add_vertex(("subdivide", e), where.get(u)))
        routes[e] = add_path(e, [*chain, image[v]])

    for port in unmatched:
        group = big_groups[port]
        center = ("ground", port)
        for i in range(k - len(cut(host_edges, group))):
            add_path(("extra arm", port, i),
                     [center, add_vertex(("extra middle", port, i), port),
                      add_vertex(("extra end", port, i), port), add_vertex(("leaf", port, i))])
        inside = {f: ends for f, ends in host_edges.items() if set(ends) <= group}
        grounding, used = {}, set()
        for f in cut(host_edges, group):
            start, = set(host_edges[f]) & group
            first, = [e for e, ends in inside.items() if start in ends]
            middle, = set(inside[first]) - {start}
            last, = [e for e, ends in inside.items() if set(ends) == {middle, center}]
            path = first, last
            assert vertices_on(host_edges, start, path)[-1] == center
            assert not used.intersection(path)
            used.update(path)
            grounding[f] = path
        grounded[port] = grounding

    q = Graph(new_labels, host_edges)
    transport_marks(p, q, image, routes)
    host_orders = {
        pi[port]: tuple(next(f for f in routes[e] if f in cut(q.edges, big_groups[pi[port]]))
                        for e in order)
        for port, order in original_orders.items()
    }
    host_orders.update({port: tuple(f for f in q.edges if f in grounding)
                        for port, grounding in grounded.items()})

    pt, qt = torso(p, groups, original_orders), torso(q, big_groups, host_orders)
    tr = {e: tuple(f for f in routes[e] if f in qt.edges) for e in pt.edges}
    tm = {**{v: image[v] for v in pt.labels if v not in groups}, **pi}
    verify(pt, qt, tm, tr, le)
    lm, lr = {}, {}
    for port in groups:
        target = pi[port]
        lp = limb(p, groups[port], port, original_orders[port])
        lq = limb(q, big_groups[target], target, host_orders[target])
        lm[port] = {**{v: image[v] for v in lp.labels if v != port}, port: target}
        lr[port] = {e: tuple(f for f in routes[e] if f in lq.edges) for e in lp.edges}
        verify(lp, lq, lm[port], lr[port], le)
        # Internally, store boundary routes starting at the root on either side.
        lr[port] = {e: tuple(reversed(path)) if lp.edges[e][1] == port else path
                    for e, path in lr[port].items()}

    mapping, trails, counts = assemble(p, q, groups, big_groups, pt, qt, tm, tr, lm, lr, grounded)
    ends = prescribed_ends(p, groups, tr, lr)
    check_trails(p, q, mapping, trails, ends)
    clean = {e: erase_cycles(q.edges, mapping[u], trails[e]) for e, (u, _) in p.edges.items()}
    assert all((path[0], path[-1]) == ends[e] for e, path in clean.items())
    verify(p, q, mapping, clean, le)
    totals.update(counts)
    usage = Counter()
    for e in crossings:
        via = set(vertices_on(qt.edges, tm[pt.edges[e][0]], tr[e])) & grounded.keys()
        assert via == set(passages.get(e, ()))
        usage.update(via)
        totals["routes through two unmatched sets"] += len(via) == 2
        totals["single-edge quotient routes between matched sets"] += len(tr[e]) == 1
        totals["longer quotient routes between matched sets"] += len(tr[e]) > 1
    totals["unmatched sets used by two routes"] += sum(n == 2 for n in usage.values())
    if controls:
        trail_controls(p, q, mapping, trails, crossings[1], totals)


def control_symmetric(k, totals):
    # The torso pairs ports along the unchanged cut edges. The limb rooted
    # comparison interchanges two arms, as required by its permuted numbering.
    p = Graph(dict.fromkeys(("x", "a", "b", "y"), 0),
              {"xa": ("x", "a"), "xb": ("x", "b"),
               "ay": ("a", "y"), "by": ("b", "y")})
    p.edges.update({i: ("x", "y") for i in range(k - 2)})
    groups = {"L": {"x", "a", "b"}}
    order = ("ay", "by", *range(k - 2))
    t = torso(p, groups, {"L": order})
    tr = {e: (e,) for e in t.edges}
    tm = identity(t.labels)
    verify(t, t, tm, tr)
    lp = limb(p, groups["L"], "L", order)
    lq = limb(p, groups["L"], "L", ("by", "ay", *range(k - 2)))
    lm = {"L": {"L": "L", "x": "x", "a": "b", "b": "a"}}
    swap = {"xa": "xb", "xb": "xa", "ay": "by", "by": "ay"}
    lr = {"L": {e: (swap.get(e, e),) for e in lp.edges}}
    verify(lp, lq, lm["L"], lr["L"])
    mapping, trails, _ = assemble(p, p, groups, groups, t, t, tm, tr, lm, lr, {})
    expect_rejection(p, p, mapping, trails, "route does not walk", check=check_trails)
    totals["rejected controls"] += 1


def main():
    seed, samples = 4107, 40
    rng = random.Random(seed)
    totals = Counter()
    for k in (1, 2, 3, 4):
        for sample in range(samples):
            instance(k, rng, totals, controls=k > 1 and sample == 0)
        if k > 1:
            control_symmetric(k, totals)
    print(f"gluing seed {seed}: {samples} comparisons each for k=1,2,3,4")
    for key in ("two-ended attachments", "zero attachments", "unmatched port passages",
                "routes through two unmatched sets", "unmatched sets used by two routes",
                "single-edge quotient routes between matched sets",
                "longer quotient routes between matched sets",
                "rejected controls", "backtracks rejected", "image revisits rejected"):
        print(f"{key}: {totals[key]}")


if __name__ == "__main__":
    main()
