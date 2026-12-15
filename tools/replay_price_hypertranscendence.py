"""Build and replay the American put price theorems in an empty Lean kernel."""

from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent.parent
MODULE = "AmericanPutConvexity.PriceHypertranscendence"
PUBLIC = (
    "price_spot",
    "price_no_closed_form",
    "price_maturity",
    "price_no_maturity_formula",
    "price_observable",
    "price_regimes",
    "price_log_spot",
    "price_shift_independence",
    "price_no_recurrence",
    "price_fixed_date",
    "price_no_gaussian_formula",
    "price_at_or_above_strike",
)
ROOTS = ["AmericanPutConvexity.StatementCheck." + name for name in PUBLIC]


def source_files():
    """Include the build imports too, even if no declaration from one survives replay."""
    paths = {Path("lean-toolchain"), Path("lakefile.toml"), Path("lake-manifest.json"),
             Path("tools/ProofDependencyAudit.lean"), Path("tools") / Path(__file__).name}
    pending = [MODULE]
    while pending:
        path = Path(*pending.pop().split(".")).with_suffix(".lean")
        if path in paths:
            continue
        paths.add(path)
        pending.extend(re.findall(r"^(?:(?:public|meta|private) )*import (AmericanPutConvexity\.[\w.]+)",
                                  (ROOT / path).read_text(), re.M))
    return sorted(paths)


def source_hashes():
    """Record the exact inputs, including uncommitted changes in the working tree."""
    return {str(path): sha256((ROOT / path).read_bytes()).hexdigest() for path in source_files()}


def audit_program():
    """Reuse the closure traversal, self-tests and actual kernel replay unchanged."""
    tool = (ROOT / "tools/ProofDependencyAudit.lean").read_text()
    start = tool.index("def auditRoots : Array Name := #[")
    end = tool.index("def allowedAxioms", start)
    names = ",\n  ".join("`" + name for name in ROOTS)
    tool = tool[:start] + "def auditRoots : Array Name := #[\n  " + names + "]\n\n" + tool[end:]
    old = "withImportModules #[{ module := `AmericanPutConvexity.Stopping.AEHorizonCurvature }]"
    if tool.count(old) != 1:
        raise RuntimeError("Unexpected audit import")
    if not (ROOT / ".git").exists():
        tool = tool.replace('(← gitRevision ".")', '"source archive"')
    return tool.replace(old, "withImportModules #[{ module := `" + MODULE + " }]")


def main():
    source = ROOT / "AmericanPutConvexity/PriceHypertranscendence.lean"
    names = re.findall(r"^#print axioms (AmericanPutConvexity\.[\w.]+)$", source.read_text(), re.M)
    if names != ROOTS:
        raise RuntimeError("Unexpected theorem list in the public module")
    hashes = source_hashes()
    subprocess.run(["lake", "build", MODULE], cwd=ROOT, check=True)
    with TemporaryDirectory() as folder:
        path = Path(folder) / "ReplayPrice.lean"
        path.write_text(audit_program())
        result = Path(folder) / "replay.json"
        subprocess.run(["lake", "env", "lean", "--run", str(path), str(result), "--replay"],
                       cwd=ROOT, check=True)
        data = json.loads(result.read_text())
    if (data["roots"] != ROOTS or not data["fresh_kernel_replay_passed"]
            or not data["negative_controls_passed"]
            or set(data["axioms"]) != {"propext", "Classical.choice", "Quot.sound"}):
        raise RuntimeError("Price proof audit failed")
    if hashes != source_hashes():
        raise RuntimeError("Source files changed during the build or replay")
    for row in data["modules"]:
        module = row["module"]
        if module.startswith("AmericanPutConvexity.") and module.replace(".", "/") + ".lean" not in hashes:
            raise RuntimeError(f"Missing source for replayed module {module}")
    data["source_sha256"] = hashes
    out = ROOT / ".lake/price-hypertranscendence-audit.json"
    out.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")
    print(f"Verified {len(ROOTS)} roots. Wrote {out}")


if __name__ == "__main__":
    main()
