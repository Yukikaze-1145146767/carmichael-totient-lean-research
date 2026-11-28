import CTC.UniversalTotientMultiplier
import TopBlockSearch.P37.Layer1
import TopBlockSearch.P37.Layer2
import TopBlockSearch.P37.Layer3
import TopBlockSearch.P37.Layer4
import TopBlockSearch.P127.Layer1
import TopBlockSearch.P127.Layer2
import TopBlockSearch.P127.Layer3
import TopBlockSearch.P127.Layer4
import TopBlockSearch.P127.Layer5

namespace Carmichael

theorem batch_37 {s w r c : ℕ}
    (hn : Counterexample (37^(s+1)*w)) (hw : ¬ 37 ∣ w) (hc : 0 < c)
    (hpc : ¬ 37 ∣ c) (hf : w.totient = 37^r*(37-1)*c.totient) :
    (r+s = 1 → ¬ 149 ∣ c → False) ∧
    (r+s = 1 → ¬ 223 ∣ c → False) ∧
    (r+s = 1 → ¬ 1999 ∣ c → False) ∧
    (r+s = 2 → ¬ 149 ∣ c → ¬ 223 ∣ c → False) ∧
    (r+s = 2 → ¬ 149 ∣ c → ¬ 1999 ∣ c → False) ∧
    (r+s = 2 → ¬ 223 ∣ c → ¬ 1999 ∣ c → False) ∧
    (r+s = 2 → ¬ 5477 ∣ c → False) ∧
    (r+s = 3 → ¬ 149 ∣ c → ¬ 223 ∣ c → ¬ 1999 ∣ c → False) ∧
    (r+s = 3 → ¬ 223 ∣ c → ¬ 5477 ∣ c → False) ∧
    (r+s = 3 → ¬ 1999 ∣ c → ¬ 5477 ∣ c → False) ∧
    (r+s = 4 → ¬ 223 ∣ c → ¬ 1999 ∣ c → ¬ 5477 ∣ c → False) :=
  ⟨TopBlocks37.exclude_149 hn hw hc hpc hf,
    TopBlocks37.exclude_223 hn hw hc hpc hf,
    TopBlocks37.exclude_1999 hn hw hc hpc hf,
    TopBlocks37.exclude_149_223 hn hw hc hpc hf,
    TopBlocks37.exclude_149_1999 hn hw hc hpc hf,
    TopBlocks37.exclude_223_1999 hn hw hc hpc hf,
    TopBlocks37.exclude_5477 hn hw hc hpc hf,
    TopBlocks37.exclude_149_223_1999 hn hw hc hpc hf,
    TopBlocks37.exclude_223_5477 hn hw hc hpc hf,
    TopBlocks37.exclude_1999_5477 hn hw hc hpc hf,
    TopBlocks37.exclude_223_1999_5477 hn hw hc hpc hf⟩

#print axioms batch_37

open Lean Elab Command in
run_cmd do
  for ax in ← collectAxioms ``batch_37 do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError m!"unexpected axiom: {ax}"

theorem batch_127 {s w r c : ℕ}
    (hn : Counterexample (127^(s+1)*w)) (hw : ¬ 127 ∣ w) (hc : 0 < c)
    (hpc : ¬ 127 ∣ c) (hf : w.totient = 127^r*(127-1)*c.totient) :
    (r+s = 1 → ¬ 37339 ∣ c → False) ∧
    (r+s = 2 → ¬ 870967 ∣ c → False) ∧
    (r+s = 3 → ¬ 37339 ∣ c → ¬ 870967 ∣ c → False) ∧
    (r+s = 3 → ¬ 602224603 ∣ c → False) ∧
    (r+s = 3 → ¬ 1806673807 ∣ c → False) ∧
    (r+s = 4 → ¬ 2287 ∣ c → ¬ 1806673807 ∣ c → False) ∧
    (r+s = 5 → ¬ 870967 ∣ c → ¬ 602224603 ∣ c → False) :=
  ⟨TopBlocks127.exclude_37339 hn hw hc hpc hf,
    TopBlocks127.exclude_870967 hn hw hc hpc hf,
    TopBlocks127.exclude_37339_870967 hn hw hc hpc hf,
    TopBlocks127.exclude_602224603 hn hw hc hpc hf,
    TopBlocks127.exclude_1806673807 hn hw hc hpc hf,
    TopBlocks127.exclude_2287_1806673807 hn hw hc hpc hf,
    TopBlocks127.exclude_870967_602224603 hn hw hc hpc hf⟩

#print axioms batch_127

open Lean Elab Command in
run_cmd do
  for ax in ← collectAxioms ``batch_127 do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError m!"unexpected axiom: {ax}"

end Carmichael
