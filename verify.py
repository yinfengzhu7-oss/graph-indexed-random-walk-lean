"""Build all proof modules, audit axioms, and record source-bound evidence."""

import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys


ROOT = Path(__file__).resolve().parent
MATHLIB_REV = "5ed2965256430c3649e86755f9576b54eca72435"
MANUSCRIPT_SHA256 = "02f66497dfd9e0510d542dc5605020a96652b8ffcb5e64214d436f3fc46a01e1"
MAIN_PROOFS = ["GIRW.bhm_verified", "GIRW.lnr_verified", "GIRW.lnr_strict_verified"]


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake", default="lake", help="Lake executable (default: lake on PATH)")
    args = parser.parse_args()
    lake = shutil.which(args.lake)
    if lake is None:
        parser.error("Lake not found. Install Lean via elan, or pass --lake /path/to/lake.")

    env = os.environ.copy()
    # Required when --lake names a bundled toolchain outside PATH.
    path_key = next((key for key in env if key.upper() == "PATH"), "PATH")
    env[path_key] = str(Path(lake).parent) + os.pathsep + env.get(path_key, "")
    logs = ROOT / "verification"
    logs.mkdir(exist_ok=True)

    def record(result):
        (logs / "verification.json").write_text(
            json.dumps(result, indent=2) + "\n", encoding="utf-8"
        )

    def run(stage, command):
        print(f"{stage}: running", flush=True)
        process = subprocess.run(
            command, cwd=ROOT, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT
        )
        output = process.stdout.decode("utf-8", errors="replace")
        (logs / f"{stage}.log").write_text(output, encoding="utf-8")
        if process.returncode:
            print(output, flush=True)
            raise RuntimeError(f"{stage} failed with exit code {process.returncode}")
        print(f"{stage}: passed", flush=True)
        return output

    record({"status": "running", "whole_paper_verified": False})
    try:
        modules = sorted((ROOT / "GIRW").glob("*.lean"))
        require(bool(modules), "No proof modules found")
        sources = [ROOT / "GIRW.lean", *modules, ROOT / "Audit.lean",
                   ROOT / "lakefile.toml", ROOT / "lean-toolchain",
                   ROOT / "lake-manifest.json", ROOT / "verify.py"]
        manuscript = ROOT / "paper" / "GraphIndexedRandomWalk.pdf"
        manuscript_present = manuscript.is_file()
        if manuscript_present:
            require(digest(manuscript) == MANUSCRIPT_SHA256,
                    "Manuscript PDF differs from the version used for the formalization")
            sources.append(manuscript)
        aggregate = (ROOT / "GIRW.lean").read_text(encoding="utf-8")
        for module in modules:
            require(re.search(r"^import GIRW\." + re.escape(module.stem) + r"\s*$", aggregate, re.M),
                    f"Module omitted from axiom-audited aggregate: {module.name}")
        initial_hashes = {p.relative_to(ROOT).as_posix(): digest(p) for p in sources}
        toolchain = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
        require(toolchain == "leanprover/lean4:v4.34.0", "Unexpected Lean toolchain pin")
        manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
        mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")
        require(mathlib["type"] == "git" and mathlib["rev"] == MATHLIB_REV,
                "Unexpected mathlib revision in manifest")

        run("build", [lake, "build", "GIRW", *["GIRW." + p.stem for p in modules]])
        version = run("toolchain", [lake, "env", "lean", "--version"]).strip()
        require(re.search(r"\bversion 4\.34\.0\b", version), "Unexpected running Lean version")

        revisions = {}
        for package in manifest["packages"]:
            require(package["type"] == "git", f"Non-Git dependency: {package['name']}")
            checkout = ROOT / manifest["packagesDir"] / package["name"]
            actual = subprocess.check_output(
                ["git", "-C", str(checkout), "rev-parse", "HEAD"], env=env
            ).decode("utf-8").strip()
            require(actual == package["rev"], f"Revision mismatch: {package['name']}")
            dirty = subprocess.check_output(
                ["git", "-C", str(checkout), "status", "--porcelain", "--untracked-files=no"], env=env
            ).decode("utf-8").strip()
            require(not dirty, f"Modified dependency sources: {package['name']}")
            revisions[package["name"]] = actual

        audit = run("axioms", [lake, "env", "lean", "Audit.lean"])
        require("GIRW_AXIOM_AUDIT_OK" in audit, "Missing successful axiom-audit marker")
        require("GIRW_MAIN_THEOREMS_CHECKED" in audit, "Missing main theorem type-check marker")
        require(initial_hashes == {p.relative_to(ROOT).as_posix(): digest(p) for p in sources},
                "Sources changed during verification")

        entries = []
        for path in sources:
            declarations = len(re.findall(
                r"(?m)^\s*(?:@\[[^\]]+\]\s*)?(?:theorem|lemma)\s+",
                path.read_text(encoding="utf-8")
            )) if path.suffix == ".lean" else 0
            entries.append({"path": path.relative_to(ROOT).as_posix(), "sha256": digest(path),
                            "explicit_theorems": declarations})
        count = sum(entry["explicit_theorems"] for entry in entries)
        record({
            "status": "passed",
            "checked_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
            "lean_version": "4.34.0", "lean_version_output": version,
            "mathlib_tag": "v4.34.0", "mathlib_commit": MATHLIB_REV,
            "dependency_revisions_checked": revisions,
            "build_passed": True, "axiom_audit_passed": True,
            "allowed_axioms": ["propext", "Classical.choice", "Quot.sound"],
            "explicit_theorem_count": count, "sources": entries,
            "whole_paper_verified": True, "bhm_theorem_proved": True,
            "lnr_theorem_proved": True, "lnr_strict_theorem_proved": True,
            "main_proofs": MAIN_PROOFS, "manuscript_sha256": MANUSCRIPT_SHA256,
            "manuscript_path": manuscript.relative_to(ROOT).as_posix() if manuscript_present else None,
            "manuscript_file_checked": manuscript_present,
            "manuscript_hash_origin": "Identifier of the supplied manuscript; when present, "
                                      "the included PDF is checked against this hash.",
            "note": "Exact main targets and all imported GIRW declarations passed the axiom audit. "
                    "Equivalent proof routes are documented in FORMAL_COVERAGE_REVIEW.md."
        })
        print(f"CHECKED: {count} explicit theorems; all three main targets proved and axiom-audited.", flush=True)
    except Exception as error:
        record({"status": "failed", "error": str(error), "whole_paper_verified": False})
        raise


if __name__ == "__main__":
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    main()
