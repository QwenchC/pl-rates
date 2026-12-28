"""Rebuild the six papers from source, inventory proof dependencies, replay in leanchecker.
Usage from Linux or WSL: python3 tools/check.py --packages /path/to/.lake/packages
All output goes to a new directory. The repository is left untouched.
"""
from __future__ import annotations
import argparse
import collections
import concurrent.futures as futures
import datetime
import graphlib
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time

HOME = Path(__file__).resolve().parent.parent
FORMAL = HOME / "formal"
ROOTS = ("PL01", "Family", "Papers")
REV = "15fe1e4eb92a37c66db923a0fa96596d7b504a35"
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}

def require(cond, msg):
    if not cond:
        raise ValueError(msg)

def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()

def save(path, record):
    path.write_text(json.dumps(record, ensure_ascii=False, indent=2, sort_keys=True)+"\n", encoding="utf8")

def graph():
    names = {".".join(p.relative_to(FORMAL).with_suffix("").parts): p for p in FORMAL.rglob("*.lean")
             if p.relative_to(FORMAL).parts[0].removesuffix(".lean") in ROOTS}
    imports = {}
    for m, file in names.items():
        s = file.read_text(encoding="utf8")
        require(not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|sorryAx)\b", s),
                f"Review unexpected directive in {m}")
        imports[m] = sorted(re.findall(r"^import ((?:PL01|Family|Papers)(?:\.[a-zA-Z0-9_]+)*)\s*$", s, re.M))
    order = list(graphlib.TopologicalSorter(imports).static_order())
    require(names.keys() == set(order), "Unresolved imports")
    def reach(m):
        todo = {m}
        for t in reversed(order):
            if t in todo:
                todo.update(imports[t])
        return todo
    require(reach("Papers") == names.keys(), "Unreachable modules " + str(names.keys()-reach("Papers")))
    return names, imports, reach

def inventory(output, names):
    expected = {}
    counts = collections.Counter()
    unique = set()
    axioms = collections.Counter()
    public = {}
    full = []
    for row in output.splitlines():
        if row.startswith("MODULE\t"):
            _, m, size = row.split("\t")
            require(m not in expected, "Module twice " + m)
            expected[m] = int(size)
        elif row.startswith("DECL\t"):
            c = json.loads(row[5:])
            m, name = c["module"], c["name"]
            require(m in expected and m in names, "Extra module " + m)
            counts[m] += 1
            unique.add(name)
            axes = set(c["axioms"])
            require(axes <= ALLOWED and c["type"] not in ("postulate", "quotient"), f"{name} {axes}")
            axioms.update(axes)
            full.append(c)
            if c["type"] == "theorem" and c["public"] and c["line"] > 0:
                # Include only declarations whose source line actually starts a named theorem/lemma.
                line = sources[m][c["line"]-1]
                if not re.search(r"\b(?:lemma|theorem)\s+[\w'.«»]+", line):
                    continue
                if re.search(r"\.(eq_\d+|eq_def|eq_unfold|congr_simp|match_\d+)$", name):
                    continue
                require(name not in public, "Duplicate theorem " + name)
                require(c["statement"].strip(), "Missing type of " + name)
                public[name] = {t:c[t] for t in ("module","line","statement","axioms")}
        else:
            raise ValueError("Unexpected audit output " + row[:350])
    require(expected.keys() == names.keys(), "Audit skipped modules " + str(names.keys()-expected.keys()))
    require(all(counts[m] == size for m,size in expected.items()), "Incomplete inventory")
    families = collections.Counter(t["module"].split(".")[0] for t in public.values())
    return full, public, {"rows":len(full),"distinct_names":len(unique),
        "named_source_theorems":len(public), "named_by_library":dict(families),
        "axiom_use_by_row":dict(axioms),"allowed_axioms":sorted(ALLOWED),
        "unexpected_axioms":[], "counts_by_module":expected}

sources = {}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packages", type=Path, default=FORMAL/".lake/packages")
    parser.add_argument("--out", type=Path, help="empty or new isolated location (default temporary)")
    parser.add_argument("--jobs", type=int, default=3, help="parallel modules")
    parser.add_argument("--threads", type=int, default=3, help="threads per Lean process")
    parser.add_argument("--checker-threads", type=int, default=3)
    args = parser.parse_args()
    require(min(args.jobs, args.threads, args.checker_threads) >= 1, "All worker counts must be positive")
    pkgs = args.packages.resolve()
    dep = pkgs / "mathlib"
    git = lambda *a: subprocess.check_output(["git",*a], cwd=dep, text=True).strip()
    require(git("rev-parse","HEAD") == REV, "Wrong mathlib commit")
    require(not git("status","--porcelain","--untracked-files=no"), "Tracked changes in mathlib")
    require((dep/".lake/build/lib/lean/Mathlib.olean").exists(), "Build pinned mathlib first")
    out = (args.out or Path(tempfile.mkdtemp(prefix="pl01-six-"))).resolve()
    out.mkdir(parents=True,exist_ok=True)
    require(not any(out.iterdir()), "Output directory must be empty")
    print("Working directory", out, flush=True)
    obj = out / "olean"
    obj.mkdir()
    results = out / "evidence"
    results.mkdir()
    names, imports, reach = graph()
    env = os.environ.copy()
    env.pop("LEAN_SRC_PATH",None)
    env["LEAN_PATH"] = os.pathsep.join(map(str,[obj,*sorted(pkgs.glob("*/.lake/build/lib/lean"))]))
    env["LEAN_NUM_THREADS"] = str(args.threads)
    def run(argv, threads=None):
        r = subprocess.run(argv,cwd=FORMAL,env=env if threads is None else {**env,"LEAN_NUM_THREADS":str(threads)},
                stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,encoding="utf8")
        if r.returncode:
            print(r.stdout[-20000:],flush=True)
            r.check_returncode()
        return r.stdout
    version = run(["lean","--version"]).strip()
    require((FORMAL/"lean-toolchain").read_text().strip().split(":v")[-1] in version, "Lean version mismatch")
    rec = {"lean":version,"mathlib":REV,"started":datetime.datetime.now(datetime.timezone.utc).isoformat(),
           "jobs":args.jobs,"threads":args.threads,"checker_threads":args.checker_threads}
    hashes = {m:digest(file) for m,file in names.items()}
    for m,file in names.items():
        sources[m] = file.read_text(encoding="utf8").splitlines()
    def compile_one(m):
        p = names[m].relative_to(FORMAL)
        target = obj / p.with_suffix(".olean")
        target.parent.mkdir(parents=True,exist_ok=True)
        start = time.monotonic()
        log = run(["lean","-j"+str(args.threads),"-o",str(target),str(p)])
        require("warning:" not in log and "sorryAx" not in log, "Warning or proof hole " + m + "\n" + log[-3000:])
        return {"module":m, "sha256":hashes[m], "lines":len(sources[m]), "imports":imports[m],
                "warnings":log.count("warning:"), "seconds":round(time.monotonic()-start,3)}
    start = time.monotonic()
    sorter = graphlib.TopologicalSorter(imports)
    sorter.prepare()
    done = []
    active = set()
    with futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while sorter.is_active():
            active.update(pool.submit(compile_one,m) for m in sorted(sorter.get_ready()))
            tasks, active = futures.wait(active,return_when=futures.FIRST_COMPLETED)
            for t in tasks:
                r = t.result()
                done.append(r)
                sorter.done(r["module"])
                print(f"[{len(done)}/{len(names)}] {r['module']}",flush=True)
    rec["build_seconds"] = round(time.monotonic()-start,3)
    rec["modules"] = sorted(done,key=lambda t:t["module"])
    rec["entry_dependencies"] = {m:sorted(reach(m)) for m in sorted(names) if m.startswith("Papers.Paper")}
    print("Auditing constants and transitive axioms",flush=True)
    audit = HOME / "tools/Audit.lean"
    rec["audit_program_sha256"] = digest(audit)
    full, public, stats = inventory(run(["lean","-j"+str(args.threads),str(audit)]),names)
    rec["inventory"] = stats
    save(results/"theorems.json",public)
    packed = "\n".join(json.dumps(r,ensure_ascii=False,sort_keys=True) for r in full)+"\n"
    (results/"declarations.jsonl.gz").write_bytes(gzip.compress(packed.encode("utf8"),mtime=0))
    print("Replaying all modules in leanchecker",flush=True)
    start = time.monotonic()
    log = run(["leanchecker","--verbose",*ROOTS],threads=args.checker_threads)
    (results/"kernel.log").write_text(log,encoding="utf8")
    checked = re.findall(r"^replaying (\S+)",log,re.M)
    require(names.keys()==set(checked) and len(checked)==len(names), "Incomplete kernel replay")
    require(all(digest(p)==hashes[m] for m,p in names.items()),"Source changed during run")
    rec["leanchecker"] = {"modules":checked,"seconds":round(time.monotonic()-start,3)}
    rec["evidence_sha256"] = {p.name:digest(p) for p in sorted(results.iterdir())}
    rec["result"] = "PASS"
    rec["ended"] = datetime.datetime.now(datetime.timezone.utc).isoformat()
    save(results/"check.json",rec)
    print("PASS",len(checked),"modules",len(public),"named theorems",stats["distinct_names"],"distinct constants")

if __name__ == "__main__":
    main()
