import argparse
import os
import shutil
import subprocess
from pathlib import Path

from search_top_blocks import prime, render, search_layers


ROOT = Path(__file__).resolve().parents[1]
DEFAULT_CASES = [(37, 4, 6000), (127, 6, 1810000000)]


def case_spec(text):
    try:
        p, layers, limit = map(int, text.split(":"))
    except ValueError:
        raise argparse.ArgumentTypeError("使用 P:J:Q，例如 37:4:6000") from None
    if not prime(p) or layers < 1 or limit < 2:
        raise argparse.ArgumentTypeError("P 必须是素数，J 至少为 1，Q 至少为 2")
    return p, layers, limit


def write_module(name, source):
    path = ROOT.joinpath(*name.split(".")).with_suffix(".lean")
    if path.exists() and path.read_text(encoding="utf-8") == source:
        return
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(source, encoding="utf-8")


def batch_statement(p, by_layer):
    propositions, proofs = [], []
    for j, blocks in by_layer.items():
        for group, _ in blocks:
            absent = [f"¬ {v.q} ∣ c" for v in group]
            propositions.append("(" + " → ".join([f"r+s = {j}", *absent, "False"]) + ")")
            name = "exclude_" + "_".join(str(v.q) for v in group)
            proofs.append(f"TopBlocks{p}.{name} hn hw hc hpc hf")
    if not proofs:
        return []
    proof = proofs[0] if len(proofs) == 1 else "⟨" + ",\n    ".join(proofs) + "⟩"
    return [f"theorem batch_{p} {{s w r c : ℕ}}",
            f"    (hn : Counterexample ({p}^(s+1)*w)) (hw : ¬ {p} ∣ w) (hc : 0 < c)",
            f"    (hpc : ¬ {p} ∣ c) (hf : w.totient = {p}^r*({p}-1)*c.totient) :",
            "    " + " ∧\n    ".join(propositions) + " :=", "  " + proof, "",
            f"#print axioms batch_{p}", "",
            "open Lean Elab Command in", "run_cmd do",
            f"  for ax in ← collectAxioms ``batch_{p} do",
            "    unless [`propext, `Classical.choice, `Quot.sound].contains ax do",
            '      throwError m!"unexpected axiom: {ax}"', ""]


def generate(cases):
    imports = ["import CTC.UniversalTotientMultiplier"]
    declarations = ["namespace Carmichael", ""]
    for p, layers, limit in cases:
        by_layer = search_layers(p, layers, limit)
        for name, source in render(p, by_layer, split=True).items():
            write_module(name, source)
            if not name.endswith(".Facts"):
                imports.append("import " + name)
        declarations.extend(batch_statement(p, by_layer))
        counts = ", ".join(f"J={j}: {len(blocks)}" for j, blocks in by_layer.items())
        print(f"p={p}, q≤{limit} | {counts}", flush=True)
    write_module("TopBlockSearch", "\n".join([*imports, "", *declarations, "end Carmichael", ""]))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="搜索各指数层并用 Lake 编译和检查全部排除证书")
    parser.add_argument("--case", type=case_spec, action="append", metavar="P:J:Q")
    parser.add_argument("--generate-only", action="store_true", help="只写 Lean 源码")
    args = parser.parse_args()
    cases = args.case or DEFAULT_CASES
    if len({p for p, _, _ in cases}) != len(cases):
        parser.error("每个素数只指定一个搜索范围")
    generate(cases)
    if not args.generate_only:
        local = ROOT / ".tools/lean-4.34.0-windows/bin/lake.exe"
        lake = str(local) if os.name == "nt" and local.exists() else shutil.which("lake")
        if not lake:
            parser.exit(1, "需要与 lean-toolchain 匹配的 Lake。\n")
        env = os.environ.copy()
        env["PATH"] = str(Path(lake).parent) + os.pathsep + env.get("PATH", "")
        raise SystemExit(subprocess.run([lake, "build", "+TopBlockSearch"], cwd=ROOT, env=env).returncode)
