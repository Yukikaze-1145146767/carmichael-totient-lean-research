import TopBlockSearch.P37.Facts

namespace Carmichael.TopBlocks37

theorem exclude_149_223 {s w r c : ℕ}
    (hn : Counterexample (37^(s+1)*w)) (hw : ¬ 37 ∣ w) (hc : 0 < c)
    (hpc : ¬ 37 ∣ c) (hf : w.totient = 37^r*(37-1)*c.totient)
    (he : r+s = 2)
    (absent_149 : ¬ 149 ∣ c)
    (absent_223 : ¬ 223 ∣ c)
    : False := by
  have cop_223 := prime_223.coprime_iff_not_dvd.mpr absent_223
  have phi_223 := Nat.totient_prime prime_223
  have cop_33227 : Nat.Coprime (149*223) c := Nat.coprime_mul_iff_left.mpr
    ⟨prime_149.coprime_iff_not_dvd.mpr absent_149, cop_223⟩
  have phi_33227 : (33227 : ℕ).totient = 32856 := by
    change ((149 : ℕ)*223).totient = _
    rw [Nat.totient_mul (by decide : Nat.Coprime 149 223), Nat.totient_prime prime_149, phi_223]
  exact hn.top_block_not_coprime (x := 33227) (h := 54) prime_37 hw hc hpc hf
    (by decide) (by decide) (by decide) (by decide) mult_54
    (by rw [phi_33227, he]; decide) cop_33227

#print axioms exclude_149_223

theorem exclude_149_1999 {s w r c : ℕ}
    (hn : Counterexample (37^(s+1)*w)) (hw : ¬ 37 ∣ w) (hc : 0 < c)
    (hpc : ¬ 37 ∣ c) (hf : w.totient = 37^r*(37-1)*c.totient)
    (he : r+s = 2)
    (absent_149 : ¬ 149 ∣ c)
    (absent_1999 : ¬ 1999 ∣ c)
    : False := by
  have cop_1999 := prime_1999.coprime_iff_not_dvd.mpr absent_1999
  have phi_1999 := Nat.totient_prime prime_1999
  have cop_297851 : Nat.Coprime (149*1999) c := Nat.coprime_mul_iff_left.mpr
    ⟨prime_149.coprime_iff_not_dvd.mpr absent_149, cop_1999⟩
  have phi_297851 : (297851 : ℕ).totient = 295704 := by
    change ((149 : ℕ)*1999).totient = _
    rw [Nat.totient_mul (by decide : Nat.Coprime 149 1999), Nat.totient_prime prime_149, phi_1999]
  exact hn.top_block_not_coprime (x := 297851) (h := 6) prime_37 hw hc hpc hf
    (by decide) (by decide) (by decide) (by decide) mult_6
    (by rw [phi_297851, he]; decide) cop_297851

#print axioms exclude_149_1999

theorem exclude_223_1999 {s w r c : ℕ}
    (hn : Counterexample (37^(s+1)*w)) (hw : ¬ 37 ∣ w) (hc : 0 < c)
    (hpc : ¬ 37 ∣ c) (hf : w.totient = 37^r*(37-1)*c.totient)
    (he : r+s = 2)
    (absent_223 : ¬ 223 ∣ c)
    (absent_1999 : ¬ 1999 ∣ c)
    : False := by
  have cop_1999 := prime_1999.coprime_iff_not_dvd.mpr absent_1999
  have phi_1999 := Nat.totient_prime prime_1999
  have cop_445777 : Nat.Coprime (223*1999) c := Nat.coprime_mul_iff_left.mpr
    ⟨prime_223.coprime_iff_not_dvd.mpr absent_223, cop_1999⟩
  have phi_445777 : (445777 : ℕ).totient = 443556 := by
    change ((223 : ℕ)*1999).totient = _
    rw [Nat.totient_mul (by decide : Nat.Coprime 223 1999), Nat.totient_prime prime_223, phi_1999]
  exact hn.top_block_not_coprime (x := 445777) (h := 4) prime_37 hw hc hpc hf
    (by decide) (by decide) (by decide) (by decide) mult_4
    (by rw [phi_445777, he]; decide) cop_445777

#print axioms exclude_223_1999

theorem exclude_5477 {s w r c : ℕ}
    (hn : Counterexample (37^(s+1)*w)) (hw : ¬ 37 ∣ w) (hc : 0 < c)
    (hpc : ¬ 37 ∣ c) (hf : w.totient = 37^r*(37-1)*c.totient)
    (he : r+s = 2)
    (absent_5477 : ¬ 5477 ∣ c)
    : False := by
  have cop_5477 := prime_5477.coprime_iff_not_dvd.mpr absent_5477
  have phi_5477 := Nat.totient_prime prime_5477
  exact hn.top_block_not_coprime (x := 5477) (h := 324) prime_37 hw hc hpc hf
    (by decide) (by decide) (by decide) (by decide) mult_324
    (by rw [phi_5477, he]; decide) cop_5477

#print axioms exclude_5477

end Carmichael.TopBlocks37
