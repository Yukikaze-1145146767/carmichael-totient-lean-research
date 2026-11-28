import TopBlockSearch.P127.Facts

namespace Carmichael.TopBlocks127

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

theorem exclude_602224603 {s w r c : ℕ}
    (hn : Counterexample (127^(s+1)*w)) (hw : ¬ 127 ∣ w) (hc : 0 < c)
    (hpc : ¬ 127 ∣ c) (hf : w.totient = 127^r*(127-1)*c.totient)
    (he : r+s = 3)
    (absent_602224603 : ¬ 602224603 ∣ c)
    : False := by
  have cop_602224603 := prime_602224603.coprime_iff_not_dvd.mpr absent_602224603
  have phi_602224603 := Nat.totient_prime prime_602224603
  exact hn.top_block_not_coprime (x := 602224603) (h := 54) prime_127 hw hc hpc hf
    (by decide) (by decide) (by decide) (by decide) mult_54
    (by rw [phi_602224603, he]; decide) cop_602224603

#print axioms exclude_602224603

theorem exclude_1806673807 {s w r c : ℕ}
    (hn : Counterexample (127^(s+1)*w)) (hw : ¬ 127 ∣ w) (hc : 0 < c)
    (hpc : ¬ 127 ∣ c) (hf : w.totient = 127^r*(127-1)*c.totient)
    (he : r+s = 3)
    (absent_1806673807 : ¬ 1806673807 ∣ c)
    : False := by
  have cop_1806673807 := prime_1806673807.coprime_iff_not_dvd.mpr absent_1806673807
  have phi_1806673807 := Nat.totient_prime prime_1806673807
  exact hn.top_block_not_coprime (x := 1806673807) (h := 18) prime_127 hw hc hpc hf
    (by decide) (by decide) (by decide) (by decide) mult_18
    (by rw [phi_1806673807, he]; decide) cop_1806673807

#print axioms exclude_1806673807

end Carmichael.TopBlocks127
