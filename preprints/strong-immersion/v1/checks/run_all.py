"""Run every test from scratch and compare or save its output."""

import argparse
import difflib
import os
from pathlib import Path
import subprocess
import sys
import tempfile


TESTS = ("checker", "gluing", "limbs", "bands", "colours", "join", "padding", "split_leaf")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--save", action="store_true", help="write the expected outputs")
    args = parser.parse_args()
    checks = Path(__file__).resolve().parent
    saved = checks / "results"
    with tempfile.TemporaryDirectory(prefix=".run-", dir=checks) as directory:
        actual = Path(directory)
        env = {**os.environ, "PYTHONHASHSEED": "0", "FINITE_CHECK_RESULTS": directory}
        for name in TESTS:
            test = "test_" + name
            result = subprocess.run([sys.executable, "-B", "-u", str(checks / (test + ".py"))],
                                    cwd=checks.parent, env=env, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT)
            (actual / (test + ".out")).write_bytes(result.stdout)
            if result.returncode:
                if args.save:
                    saved.mkdir(exist_ok=True)
                    for path in actual.iterdir():
                        (saved / path.name).write_bytes(path.read_bytes())
                sys.stdout.write(result.stdout.decode())
                raise SystemExit(f"{test} exited with status {result.returncode}")
            print(f"{test} passed", flush=True)

        if args.save:
            saved.mkdir(exist_ok=True)
            for path in actual.iterdir():
                (saved / path.name).write_bytes(path.read_bytes())
            print(f"Saved {len(list(actual.iterdir()))} result files.")
            return

        different = []
        expected_names = {p.name for p in saved.iterdir() if p.is_file()}
        actual_names = {p.name for p in actual.iterdir()}
        for name in sorted(expected_names | actual_names):
            a = (actual / name).read_bytes() if name in actual_names else None
            b = (saved / name).read_bytes() if name in expected_names else None
            if a != b:
                different.append(name)
                for line in difflib.unified_diff((b or b"").decode().splitlines(keepends=True),
                                                 (a or b"").decode().splitlines(keepends=True),
                                                 fromfile="saved/" + name, tofile="run/" + name):
                    sys.stdout.write(line)
        if different:
            raise SystemExit("Results differ for " + ", ".join(different))
        print(f"All {len(actual_names)} result files match.")


if __name__ == "__main__":
    main()
