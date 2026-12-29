"""Check full coverage and reported assumptions in a proofs/check.sh log."""
from pathlib import Path
import re
import sys


def validate(log):
    if not log.startswith("Lean (version 4.33.1,"):
        raise ValueError("Unexpected Lean toolchain")
    names = sorted(p.stem for p in (Path(__file__).parent / "proofs").glob("*.lean"))
    if not names:
        raise ValueError("No Lean sources found")
    for step in ("checking", "replaying"):
        observed = sorted(re.findall(f"^{step} (\\S+)$", log, re.M))
        if observed != names:
            raise ValueError(f"Mismatch for {step}, expected {len(names)}, found {len(observed)}")
    # A print command belongs to a specific module. Several modules use the
    # same short names, so a total number of reports alone is insufficient.
    reports = 0
    for module, body in re.findall(
            r"^checking (\w+)\n(.*?)(?=^checking |^replaying |\Z)", log, re.M | re.S):
        source = Path(__file__).parent / "proofs" / (module + ".lean")
        expected = re.findall(r"^#print axioms (\S+)", source.read_text(), re.M)
        printed = re.findall(
            r"^'(.+?)' (?:depends on axioms:\s*\[[^\]]*\]|does not depend on any axioms)$",
            body, re.M,
        )
        if len(expected) != len(printed) or any(
                name != ref and not name.endswith("." + ref)
                for name, ref in zip(printed, expected)):
            raise ValueError("Unexpected or missing axiom report in " + module)
        reports += len(printed)
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    lists = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", log)
    if not lists:
        raise ValueError("No reported axiom lists")
    for row in lists:
        if not set(s.strip() for s in row.split(",")) <= allowed:
            raise ValueError("Unexpected reported axiom list " + row)
    required = (
        "Geodesics.Trim.polynomial",
        "Geodesics.Hex.minimumGap", "Geodesics.Hex.classification",
        "Geodesics.Hex.Paths.spectrum", "Geodesics.Hex.Paths.maximum",
        "Geodesics.Hex.Paths.factorization", "Geodesics.Hex.Paths.inBins",
        "Geodesics.Hex.Paths.surjective", "Geodesics.Hex.Paths.realizeBins",
        "Geodesics.Hex.Paths.optimalOrder", "Geodesics.Hex.Paths.sharp",
        "Geodesics.Hex.Paths.exactSix",
        "Geodesics.Hex.Paths.obstruction", "Geodesics.Hex.Paths.nine_recover",
    )
    for theorem in required:
        if not (f"'{theorem}' depends on axioms:" in log
                or f"'{theorem}' does not depend on any axioms" in log):
            raise ValueError("Missing axiom report for " + theorem)
    if "sorryAx" in log:
        raise ValueError("Unfinished proof")
    print(f"Checked and replayed all {len(names)} modules. "
          f"Inspected {reports} axiom reports, {len(lists)} nonempty.")


if __name__ == "__main__":
    validate(Path(sys.argv[1]).read_text())
