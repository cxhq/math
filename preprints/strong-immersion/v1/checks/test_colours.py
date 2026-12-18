"""Colour the same generated lines and compare with independent colours."""

from collections import Counter
import random

from colours import check_colouring, colour, trails
from lines import LINE_SEED, layout, pack, random_lines


def main():
    totals, control_totals = Counter(), Counter()
    control_seed = 6409
    rng = random.Random(control_seed)
    for j, sites, _, b in random_lines(totals):
        line = layout(j, sites)
        packings = [pack(line, i, totals) for i in range(len(line.bands))]
        labels, wires = colour(line, packings, b)
        assert check_colouring(line, packings, labels, b, totals) == 0
        totals["wire boundaries checked"] += sum(bool(wires) for wires in line.wires)
        totals["whole-line trails checked"] += len(trails(line, packings, labels, wires, b))

        broken, _ = colour(line, packings, b, independent_rng=rng)
        violations = check_colouring(line, packings, broken, b, control_totals)
        totals["independent lines failing"] += violations > 0
        totals["independent third-property violations"] += violations
    assert totals["independent third-property violations"] > 0
    assert totals["consecutive-band colour checks"] == control_totals["consecutive-band colour checks"]
    print(f"colours seeds {LINE_SEED}, {control_seed}: {totals['unpadded']} unpadded and "
          f"{totals['padded']} padded lines")
    for key in ("bands", "coloured paths", "ordinary paths", "consecutive-band colour checks",
                "wire boundaries checked", "whole-line trails checked", "independent lines failing",
                "independent third-property violations"):
        print(f"{key}: {totals[key]}")


if __name__ == "__main__":
    main()
