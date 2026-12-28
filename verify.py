"""Verify the published sources and archived Lean records without compiling Lean."""
from pathlib import Path
import sys

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parent
VER = ROOT / "verification"
sys.path.insert(0, str(VER / "tools"))
from check import digest, require
from verify_progress import read, correspondence
from review import checked_entries
import validate_run, kernel_scope, dependencies, proof_paths


def verify():
    manifest = (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines()
    seen = set()
    for line in manifest:
        expected, rel = line.split("  ", 1)
        file = (ROOT / rel).resolve()
        require(file.is_relative_to(ROOT) and file not in seen, rel)
        require(file.is_file() and digest(file) == expected, rel)
        seen.add(file)
    print("PASS", len(seen), "published file hashes")
    dev, trial = "dev4210", "trial28"
    evidence = VER / "evidence"
    cov = VER / "coverage"
    result = validate_run.evaluate(dev, evidence / trial)
    require(result["sources"] == result["replayed"] == 4210, "module count")
    correspondence(dev, VER / "original-sections", cov / f"index-{dev}.json")
    items = read(cov / f"review-{dev}.json")["items"]
    require(len(items) == 74, "claim count")
    for row in items:
        src = row["corrected_source"]
        require(digest(ROOT / "papers/source" / src["file"]) == src["sha256"], row["id"])
        require(row["revised_status"] == "proved", row["id"])
        card = row["pdf"]
        require(digest(cov / "preview" / card["preview"]) == card["preview_sha256"], row["id"])
    checked_entries(dev, False)
    for tag in (dev, trial):
        kernel_scope.verify(tag)
    dependencies.check(dev, trial, False)
    require(proof_paths.inspect(trial) == read(cov / f"paths-{dev}.json"), "dependency paths")
    fresh = evidence / "fresh" / trial
    data = read(fresh / "result.json")
    require(data["exit_code"] == 0 and data["result"] == "PASS"
            and data["source_check_sha256"] == result["evidence"]
            and data["object_count"] == result["sources"]
            and digest(fresh / "kernel.log") == data["log_sha256"], "fresh import record")
    print("PASS 74 mapped claims including the corrected lemma. Archived records only.")


if __name__ == "__main__":
    verify()
