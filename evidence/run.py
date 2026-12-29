"""Reproduce the finite checks in a fresh directory. Python 3.10+, no network."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent


def verify(out, full=False, census=None):
    for src in HERE.iterdir():
        if src.suffix in {".py", ".json"}:
            shutil.copyfile(src, out / src.name)

    def run(script, *args):
        print("\nChecking", script, *args, flush=True)
        subprocess.run(
            [sys.executable, "-B", "-E", "-s", script + ".py", *map(str, args)],
            cwd=out, check=True,
        )

    def report(name):
        return json.loads((out / (name + ".json")).read_text())

    if census is not None:
        source = HERE / "census"
        shutil.copytree(source, out / "census")
        program = out / "enumerate"
        # Keep assertions enabled in both languages.
        subprocess.run([os.environ.get("CXX", "c++"), "-O3", "-std=c++17",
                        str(source / "census.cpp"), "-o", str(program)], check=True)
        generated = out / "shapes"
        generated.mkdir()
        subprocess.run([str(program), str(census), str(generated)], check=True)
        run("census_check", generated)
        return

    run("small")
    run("finite", *(["--full"] if full else []))
    run("small_shells")
    run("short_walks")
    run("gaps")
    run("chain_nine")
    chain = report("chain-nine")
    assert chain["vertices"] == 802 and chain["all_pairs_per_side"] == 321201
    assert chain["shells_changed"][0] == 3
    assert chain["at_nine"] == [
        dict(zip("1234578", a)) for a in (
            [412, 334, 444, 185, 226, 96, 44],
            [407, 362, 381, 255, 191, 103, 42],
        )
    ]

    if not full:
        run("spectrum", 50, 11, 2)
        return

    run("verify_cells")
    small, large = report("independent")
    assert (small["vertices"], small["first_moment"]) == (4678, [3, [[32, 432]]])
    assert (large["vertices"], large["first_moment"]) == (62822, [1, [[52, 1]]])
    assert large["changed_bins"] == 28 and large["locally_counted"] == 1900224
    run("interval")
    run("fork")
    run("fibonacci", 11, 128)
    fib = report("fibonacci")
    assert fib["checked_pairs"] == 18290069 and fib["sharp_through"] == 257
    run("spectrum", 2700, 31, 5)
    spec = report("spectrum")
    assert spec["enumerated_states"] == 217292 and spec["geometric_checks"] == 16200
    run("shell_basis", 2700, 9)
    assert report("pivots") == dict(counts_through=2700, extra_through=9,
                                    triangular=26983, chains_checked=26336)
    run("verify_nine")
    witness = report("distance-nine-verified")
    assert witness["vertices"] == 84358 and witness["moment_gap"] == [0]*6 + [5040]
    assert witness["checked_pairs"] == [2613460, 2612900]
    run("walk9")
    run("smoothing")
    rounding = report("smoothing-check")
    assert len(rounding) == 93 and sum(bool(r["t"]) for r in rounding) == 57
    run("determinant", 256)
    det = report("det-check")
    assert [r["k"] for r in det] == list(range(1, 257))
    assert max(r["longest"] for r in det) == 12
    run("compressed")
    binary = report("compressed-check")
    assert [r["order"] for r in binary] == list(range(1, 257))
    assert [r["order"] for r in binary if r["changed_bins"]] == list(range(1, 21))


def main():
    if not __debug__ or sys.version_info < (3, 10):
        raise SystemExit("Use Python 3.10 or newer with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    options = parser.add_mutually_exclusive_group()
    options.add_argument("--full", action="store_true",
                         help="run every example and arithmetic check except the lattice census")
    options.add_argument("--census", type=int, choices=range(1, 15), metavar="N",
                         help="run just the C++17 lattice census and exact recheck through 1 <= N <= 14")
    parser.add_argument("--output", type=Path, help="keep the run in this new directory")
    args = parser.parse_args()
    if args.output:
        target = args.output.resolve()
        target.mkdir(parents=True, exist_ok=False)
        verify(target, args.full, args.census)
        print("Results retained in", target)
    else:
        with tempfile.TemporaryDirectory(prefix="moments-") as folder:
            verify(Path(folder), args.full, args.census)
    print("\nAll selected checks passed.")


if __name__ == "__main__":
    main()
