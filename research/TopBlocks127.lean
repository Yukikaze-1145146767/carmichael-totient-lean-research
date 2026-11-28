import CTC.UniversalTotientMultiplier

namespace Carmichael.TopBlocks127

set_option maxRecDepth 8192

private theorem prime_trial {n k : ℕ} (hn : 2 ≤ n) (hk : n < k*k)
    (ht : ∀ i : Fin k, 2 ≤ i.val → ¬ i.val ∣ n) : n.Prime := by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨hn, fun i hi hib => ?_⟩
  have h : Nat.sqrt n < k := Nat.sqrt_lt.mpr hk
  exact ht ⟨i, by omega⟩ hi

private theorem prime_3 : Nat.Prime 3 :=
  prime_trial (k := 2) (by decide) (by decide) (by decide)

private theorem mult_1 : SupportedTotientMultiplier 1 :=
  supportedMultiplier_one

private theorem prime_2 : Nat.Prime 2 :=
  prime_trial (k := 2) (by decide) (by decide) (by decide)

private theorem mult_2 : SupportedTotientMultiplier 2 :=
  supportedMultiplier_prime_step prime_2 1 (by decide) mult_1 mult_1

private theorem mult_54 : SupportedTotientMultiplier 54 :=
  supportedMultiplier_prime_step prime_3 3 (by decide) mult_1 mult_2

private theorem prime_127 : Nat.Prime 127 :=
  prime_trial (k := 12) (by decide) (by decide) (by decide)

private theorem prime_37339 : Nat.Prime 37339 :=
  prime_trial (k := 194) (by decide) (by decide) (by decide)

theorem exclude_37339 {s w r c : ℕ}
    (hn : Counterexample (127^(s+1)*w)) (hw : ¬ 127 ∣ w) (hc : 0 < c)
    (hpc : ¬ 127 ∣ c) (hf : w.totient = 127^r*(127-1)*c.totient)
    (he : r+s = 1)
    (absent_37339 : ¬ 37339 ∣ c)
    : False := by
  have cop_37339 := prime_37339.coprime_iff_not_dvd.mpr absent_37339
  have phi_37339 := Nat.totient_prime prime_37339
  exact hn.top_block_not_coprime (x := 37339) (h := 54) prime_127 hw hc hpc hf
    (by decide) (by decide) (by decide) (by decide) mult_54
    (by rw [phi_37339, he]; decide) cop_37339

#print axioms exclude_37339

private theorem prime_7 : Nat.Prime 7 :=
  prime_trial (k := 3) (by decide) (by decide) (by decide)

private theorem mult_6 : SupportedTotientMultiplier 6 :=
  supportedMultiplier_prime_step prime_3 1 (by decide) mult_1 mult_2

private theorem mult_294 : SupportedTotientMultiplier 294 :=
  supportedMultiplier_prime_step prime_7 2 (by decide) mult_1 mult_6

private theorem prime_870967 : Nat.Prime 870967 :=
  prime_trial (k := 934) (by decide) (by decide) (by decide)

theorem exclude_870967 {s w r c : ℕ}
    (hn : Counterexample (127^(s+1)*w)) (hw : ¬ 127 ∣ w) (hc : 0 < c)
    (hpc : ¬ 127 ∣ c) (hf : w.totient = 127^r*(127-1)*c.totient)
    (he : r+s = 2)
    (absent_870967 : ¬ 870967 ∣ c)
    : False := by
  have cop_870967 := prime_870967.coprime_iff_not_dvd.mpr absent_870967
  have phi_870967 := Nat.totient_prime prime_870967
  exact hn.top_block_not_coprime (x := 870967) (h := 294) prime_127 hw hc hpc hf
    (by decide) (by decide) (by decide) (by decide) mult_294
    (by rw [phi_870967, he]; decide) cop_870967

#print axioms exclude_870967

theorem exclude_37339_870967 {s w r c : ℕ}
    (hn : Counterexample (127^(s+1)*w)) (hw : ¬ 127 ∣ w) (hc : 0 < c)
    (hpc : ¬ 127 ∣ c) (hf : w.totient = 127^r*(127-1)*c.totient)
    (he : r+s = 3)
    (absent_37339 : ¬ 37339 ∣ c)
    (absent_870967 : ¬ 870967 ∣ c)
    : False := by
  have cop_870967 := prime_870967.coprime_iff_not_dvd.mpr absent_870967
  have phi_870967 := Nat.totient_prime prime_870967
  have cop_32521036813 : Nat.Coprime (37339*870967) c := Nat.coprime_mul_iff_left.mpr
    ⟨prime_37339.coprime_iff_not_dvd.mpr absent_37339, cop_870967⟩
  have phi_32521036813 : (32521036813 : ℕ).totient = 32520128508 := by
    change ((37339 : ℕ)*870967).totient = _
    rw [Nat.totient_mul (by decide : Nat.Coprime 37339 870967), Nat.totient_prime prime_37339, phi_870967]
  exact hn.top_block_not_coprime (x := 32521036813) (h := 1) prime_127 hw hc hpc hf
    (by decide) (by decide) (by decide) (by decide) mult_1
    (by rw [phi_32521036813, he]; decide) cop_32521036813

#print axioms exclude_37339_870967

end Carmichael.TopBlocks127
