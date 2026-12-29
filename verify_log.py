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
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    lists = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", log)
    if not lists:
        raise ValueError("No reported axiom lists")
    for row in lists:
        if not set(s.strip() for s in row.split(",")) <= allowed:
            raise ValueError("Unexpected reported axiom list " + row)
    if "sorryAx" in log:
        raise ValueError("Unfinished proof")
    print(f"Checked and replayed all {len(names)} modules. Inspected {len(lists)} nonempty axiom reports.")


if __name__ == "__main__":
    validate(Path(sys.argv[1]).read_text())
