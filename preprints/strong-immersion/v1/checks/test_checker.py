"""Hand-made witnesses and single-condition controls for the checker."""

from dataclasses import replace
from operator import le

from checker import Graph, check_trails, expect_rejection, verify
from common import erase_cycles


def loop_controls():
    pattern = Graph({0: 0}, {"e": (0, 0)})
    host = Graph(dict.fromkeys(range(3), 0),
                 {0: (0, 1), 1: (1, 0), 2: (0, 2), 3: (2, 0), 4: (1, 1)})
    controls = [
        ((0, 0), "host edge reused"),
        ((0, 1, 2, 3), "branch vertex inside route"),
        ((0, 4, 1), "route repeats a vertex"),
        ((0,), "wrong route endpoint"),
    ]
    for walk, reason in controls:
        expect_rejection(pattern, host, {0: 0}, {"e": walk}, reason)
    for walk, reason in (controls[0], controls[1], controls[3]):
        expect_rejection(pattern, host, {0: 0}, {"e": walk}, reason, check=check_trails)
    # Repeating a nonimage is allowed in a trail, including a closed one.
    check_trails(pattern, host, {0: 0}, {"e": (0, 4, 1)}, {"e": (0, 1)})
    expect_rejection(replace(pattern, marks={0: ("e",)}), host, {0: 0}, {"e": (0, 1)},
                     "marked vertex has a loop")
    marked_host = replace(host, marks={1: (0, 1, 4)})
    expect_rejection(pattern, marked_host, {0: 0}, {"e": (0, 1)}, "marked vertex has a loop")


def trail_controls(pattern, host, images, routes):
    detour = {**routes, "e": (0, 4, 5, 6, 1)}
    ends = {"e": (0, 1), "f": (2, 2)}
    check_trails(pattern, host, images, detour, ends)
    assert erase_cycles(host.edges, 0, detour["e"]) == routes["e"]
    expect_rejection(pattern, host, images, routes, "wrong first or last edge",
                     check=lambda p, h, m, r: check_trails(p, h, m, r, {**ends, "e": (2, 1)}))


def main():
    pattern = Graph({"a": 1, "b": 2, "c": 1}, {"e": ("a", "b"), "f": ("a", "b")},
                    {"a": ("e", "f")})
    host = Graph(dict.fromkeys(range(6), 2),
                 {0: (0, 3), 1: (3, 1), 2: (0, 1), 3: (3, 2), 4: (3, 4),
                  5: (4, 5), 6: (5, 3), 7: (1, 2), 8: (0, 2)},
                 {0: (0, 2, 8)})
    # Remove the spare incident edge for the valid marked comparison.
    valid = replace(host, edges={e: ends for e, ends in host.edges.items() if e != 8},
                    marks={0: (0, 2)})
    images = {"a": 0, "b": 1, "c": 2}
    routes = {"e": (0, 1), "f": (2,)}
    verify(pattern, valid, images, routes, le)

    loops = Graph({0: 0}, {"e": (0, 0), "f": (0, 0)})
    target = Graph({0: 0, 1: 0}, {0: (0, 0), 1: (0, 1), 2: (0, 1)})
    verify(loops, target, {0: 0}, {"e": (0,), "f": (1, 2)})
    verify(Graph({}, {}), target, {}, {})

    controls = [
        (valid, {**images, "c": 1}, routes, "vertex map is not an injection into host"),
        (valid, {"a": 0, "b": 1}, routes, "vertex map domain"),
        (valid, images, {"e": (0, 1)}, "route domain"),
        (valid, images, {**routes, "e": ()}, "empty route"),
        (valid, images, {**routes, "e": (99,)}, "unknown host edge"),
        (valid, images, {**routes, "e": (1,)}, "route does not walk"),
        (valid, images, {**routes, "e": (0, 3)}, "wrong route endpoint"),
        (valid, images, {**routes, "e": (0, 3, 7)}, "branch vertex inside route"),
        (valid, images, {**routes, "e": (0, 4, 5, 6, 1)}, "route repeats a vertex"),
        (valid, images, {**routes, "f": (0, 1)}, "host edge reused"),
        (replace(valid, labels={**valid.labels, 1: 1}), images, routes, "label decreases"),
        (replace(valid, marks={}), images, routes, "mark mismatch"),
        (replace(valid, marks={0: (0, 2), 2: (3, 7)}), images, routes, "mark mismatch"),
        (host, images, routes, "marked degree mismatch"),
        (replace(valid, marks={0: (2, 0)}), images, routes, "marked edge order mismatch"),
        (replace(valid, marks={0: (0, 0)}), images, routes, "mark is not an incident-edge ordering"),
    ]
    for candidate, mapping, witness, reason in controls:
        expect_rejection(pattern, candidate, mapping, witness, reason, le)
    expect_rejection(loops, target, {0: 0}, {"e": (1, 2, 0), "f": (0,)},
                     "branch vertex inside route")
    loop_controls()
    trail_controls(pattern, valid, images, routes)
    print(f"checker: 3 positive comparisons; {len(controls) + 7} rejected comparison controls")
    print("trails: 2 accepted witnesses; 4 rejected controls")


if __name__ == "__main__":
    main()
