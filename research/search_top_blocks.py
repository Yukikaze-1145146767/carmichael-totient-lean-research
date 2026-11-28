import argparse
import sys
from dataclasses import dataclass
from functools import cache
from math import isqrt
from pathlib import Path


@cache
def divisors(n):
    small = [d for d in range(1, isqrt(n) + 1) if n % d == 0]
    return small + [n // d for d in reversed(small) if d * d != n]


@cache
def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def multiplier_step(n):
    q = max(d for d in divisors(n) if prime(d))
    rest, exponent = n, 0
    while rest % q == 0:
        rest //= q
        exponent += 1
    return q, exponent, rest


@cache
def supported(n):
    if n == 1:
        return True
    q, _, rest = multiplier_step(n)
    return rest % (q - 1) == 0 and supported(rest) and supported(rest // (q - 1))


@dataclass(frozen=True)
class Candidate:
    q: int
    d: int
    j: int


def candidate_primes(p, layers, limit):
    result = []
    power = 1
    for j in range(1, layers + 1):
        power *= p
        if power >= limit:
            break
        for d in divisors((p - 1) ** 2):
            q = 1 + power * d
            if q <= limit and prime(q):
                result.append(Candidate(q, d, j))
    return sorted(result, key=lambda v: v.q)


def search_layers(p, layers, limit):
    candidates = sorted(candidate_primes(p, layers, limit), key=lambda v: (v.j, v.q))
    result = {j: [] for j in range(1, layers + 1)}

    def visit(start, weight, rest, chosen):
        if chosen and supported(rest):
            result[weight].append((tuple(sorted(chosen, key=lambda v: v.q)), rest))
        for k in range(start, len(candidates)):
            v = candidates[k]
            if weight + v.j > layers:
                break
            if rest % v.d == 0:
                chosen.append(v)
                visit(k + 1, weight + v.j, rest // v.d, chosen)
                chosen.pop()

    visit(0, 0, (p - 1) ** 2, [])
    for blocks in result.values():
        blocks.sort(key=lambda block: tuple(v.q for v in block[0]))
    return result


def render(p, by_layer, *, split):
    modules = {}
    prefix = f"TopBlockSearch.P{p}"
    out = ["import CTC.UniversalTotientMultiplier", "import CTC.TrialDivision", "",
           f"namespace Carmichael.TopBlocks{p}", ""]
    multipliers = set()
    primes = set()
    facts = out
    visibility = "" if split else "private "

    def prove_prime(q):
        if q not in primes:
            depth = max(0, (max(0, isqrt(q) - 3).bit_length() - 1))
            proof = "by decide" if q < 4 else (
                f"prime_of_trialInterval (k := {depth}) (by decide) (by decide) "
                f"(by decide) (by decide)")
            facts.extend([f"{visibility}theorem prime_{q} : Nat.Prime {q} :=",
                          f"  {proof}", ""])
            primes.add(q)

    def prove_multiplier(h):
        if h in multipliers:
            return
        if h == 1:
            proof = "supportedMultiplier_one"
        else:
            q, exponent, rest = multiplier_step(h)
            left = rest // (q - 1)
            prove_prime(q)
            prove_multiplier(left)
            prove_multiplier(rest)
            proof = (f"supportedMultiplier_prime_step prime_{q} "
                     f"{exponent} (by decide) mult_{left} mult_{rest}")
        facts.extend([f"{visibility}theorem mult_{h} : SupportedTotientMultiplier {h} :=", f"  {proof}", ""])
        multipliers.add(h)

    for layer, blocks in by_layer.items():
        if split:
            out = [f"import {prefix}.Facts", "", f"namespace Carmichael.TopBlocks{p}", ""]
        for group, h in blocks:
            prove_multiplier(h)
            qs = [v.q for v in group]
            prove_prime(p)
            for q in qs:
                prove_prime(q)
            name = "exclude_" + "_".join(map(str, qs))
            out.extend([f"theorem {name} {{s w r c : ℕ}}",
                f"    (hn : Counterexample ({p}^(s+1)*w)) (hw : ¬ {p} ∣ w) (hc : 0 < c)",
                f"    (hpc : ¬ {p} ∣ c) (hf : w.totient = {p}^r*({p}-1)*c.totient)",
                f"    (he : r+s = {layer})"])
            out.extend(f"    (absent_{q} : ¬ {q} ∣ c)" for q in qs)
            out.append("    : False := by")
            # 由右向左生成互素乘积，使每一步只使用已经证明的等式。
            x = qs[-1]
            out.extend([f"  have cop_{x} := prime_{x}.coprime_iff_not_dvd.mpr absent_{x}",
                        f"  have phi_{x} := Nat.totient_prime prime_{x}"])
            phi = x - 1
            for q in reversed(qs[:-1]):
                value = q * x
                phi *= q - 1
                out.extend([f"  have cop_{value} : Nat.Coprime ({q}*{x}) c := Nat.coprime_mul_iff_left.mpr",
                            f"    ⟨prime_{q}.coprime_iff_not_dvd.mpr absent_{q}, cop_{x}⟩",
                            f"  have phi_{value} : ({value} : ℕ).totient = {phi} := by",
                            f"    change (({q} : ℕ)*{x}).totient = _",
                            f"    rw [Nat.totient_mul (by decide : Nat.Coprime {q} {x}), Nat.totient_prime prime_{q}, phi_{x}]"])
                x = value
            out.extend([f"  exact hn.top_block_not_coprime (x := {x}) (h := {h}) prime_{p} hw hc hpc hf",
                        f"    (by decide) (by decide) (by decide) (by decide) mult_{h}",
                        f"    (by rw [phi_{x}, he]; decide) cop_{x}", "", f"#print axioms {name}", ""])
        if split and blocks:
            out.append(f"end Carmichael.TopBlocks{p}")
            modules[f"{prefix}.Layer{layer}"] = "\n".join(out) + "\n"
    facts.append(f"end Carmichael.TopBlocks{p}")
    if not split or any(by_layer.values()):
        modules[f"{prefix}.Facts"] = "\n".join(facts) + "\n"
    return modules


def certificates(p, layers, limit):
    by_layer = search_layers(p, layers, limit)
    for j, blocks in by_layer.items():
        print(f"J={j}: {len(blocks)} excluded combinations", file=sys.stderr)
    return next(iter(render(p, by_layer, split=False).values()))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="搜索顶层素数组合并输出 Lean 排除定理")
    parser.add_argument("--prime", type=int, required=True)
    parser.add_argument("--layers", type=int, required=True)
    parser.add_argument("--limit", type=int, required=True, help="候选素数上界（含）")
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    if not prime(args.prime) or args.layers < 1 or args.limit < 2:
        parser.error("需要素数、正层数和至少为 2 的候选上界")
    args.output.write_text(certificates(args.prime, args.layers, args.limit), encoding="utf-8")
