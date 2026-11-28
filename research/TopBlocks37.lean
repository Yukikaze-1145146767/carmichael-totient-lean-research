import CTC.UniversalTotientMultiplier

namespace Carmichael.TopBlocks37

set_option maxRecDepth 8192

private theorem prime_trial {n k : ℕ} (hn : 2 ≤ n) (hk : n < k*k)
    (ht : ∀ i : Fin k, 2 ≤ i.val → ¬ i.val ∣ n) : n.Prime := by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨hn, fun i hi hib => ?_⟩
  have h : Nat.sqrt n < k := Nat.sqrt_lt.mpr hk
  exact ht ⟨i, by omega⟩ hi

private theorem prime_3 : Nat.Prime 3 :=
  prime_trial (k := 2) (by decide) (by decide) (by decide)

private theorem prime_2 : Nat.Prime 2 :=
  prime_trial (k := 2) (by decide) (by decide) (by decide)

private theorem mult_1 : SupportedTotientMultiplier 1 :=
  supportedMultiplier_one

private theorem mult_2 : SupportedTotientMultiplier 2 :=
  supportedMultiplier_prime_step prime_2 1 (by decide) mult_1 mult_1

private theorem mult_4 : SupportedTotientMultiplier 4 :=
  supportedMultiplier_prime_step prime_2 2 (by decide) mult_1 mult_1

private theorem mult_324 : SupportedTotientMultiplier 324 :=
  supportedMultiplier_prime_step prime_3 4 (by decide) mult_2 mult_4

private theorem prime_37 : Nat.Prime 37 :=
  prime_trial (k := 7) (by decide) (by decide) (by decide)

private theorem prime_149 : Nat.Prime 149 :=
  prime_trial (k := 13) (by decide) (by decide) (by decide)

theorem exclude_149 {s w r c : ℕ}
    (hn : Counterexample (37^(s+1)*w)) (hw : ¬ 37 ∣ w) (hc : 0 < c)
    (hpc : ¬ 37 ∣ c) (hf : w.totient = 37^r*(37-1)*c.totient)
    (he : r+s = 1)
    (absent_149 : ¬ 149 ∣ c)
    : False := by
  have cop_149 := prime_149.coprime_iff_not_dvd.mpr absent_149
  have phi_149 := Nat.totient_prime prime_149
  exact hn.top_block_not_coprime (x := 149) (h := 324) prime_37 hw hc hpc hf
    (by decide) (by decide) (by decide) (by decide) mult_324
    (by rw [phi_149, he]; decide) cop_149

#print axioms exclude_149

private theorem mult_8 : SupportedTotientMultiplier 8 :=
  supportedMultiplier_prime_step prime_2 3 (by decide) mult_1 mult_1

private theorem mult_216 : SupportedTotientMultiplier 216 :=
  supportedMultiplier_prime_step prime_3 3 (by decide) mult_4 mult_8

private theorem prime_223 : Nat.Prime 223 :=
  prime_trial (k := 15) (by decide) (by decide) (by decide)

theorem exclude_223 {s w r c : ℕ}
    (hn : Counterexample (37^(s+1)*w)) (hw : ¬ 37 ∣ w) (hc : 0 < c)
    (hpc : ¬ 37 ∣ c) (hf : w.totient = 37^r*(37-1)*c.totient)
    (he : r+s = 1)
    (absent_223 : ¬ 223 ∣ c)
    : False := by
  have cop_223 := prime_223.coprime_iff_not_dvd.mpr absent_223
  have phi_223 := Nat.totient_prime prime_223
  exact hn.top_block_not_coprime (x := 223) (h := 216) prime_37 hw hc hpc hf
    (by decide) (by decide) (by decide) (by decide) mult_216
    (by rw [phi_223, he]; decide) cop_223

#print axioms exclude_223

private theorem mult_24 : SupportedTotientMultiplier 24 :=
  supportedMultiplier_prime_step prime_3 1 (by decide) mult_4 mult_8

private theorem prime_1999 : Nat.Prime 1999 :=
  prime_trial (k := 45) (by decide) (by decide) (by decide)

theorem exclude_1999 {s w r c : ℕ}
    (hn : Counterexample (37^(s+1)*w)) (hw : ¬ 37 ∣ w) (hc : 0 < c)
    (hpc : ¬ 37 ∣ c) (hf : w.totient = 37^r*(37-1)*c.totient)
    (he : r+s = 1)
    (absent_1999 : ¬ 1999 ∣ c)
    : False := by
  have cop_1999 := prime_1999.coprime_iff_not_dvd.mpr absent_1999
  have phi_1999 := Nat.totient_prime prime_1999
  exact hn.top_block_not_coprime (x := 1999) (h := 24) prime_37 hw hc hpc hf
    (by decide) (by decide) (by decide) (by decide) mult_24
    (by rw [phi_1999, he]; decide) cop_1999

#print axioms exclude_1999

private theorem mult_54 : SupportedTotientMultiplier 54 :=
  supportedMultiplier_prime_step prime_3 3 (by decide) mult_1 mult_2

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

private theorem mult_6 : SupportedTotientMultiplier 6 :=
  supportedMultiplier_prime_step prime_3 1 (by decide) mult_1 mult_2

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

private theorem prime_5477 : Nat.Prime 5477 :=
  prime_trial (k := 75) (by decide) (by decide) (by decide)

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

theorem exclude_149_223_1999 {s w r c : ℕ}
    (hn : Counterexample (37^(s+1)*w)) (hw : ¬ 37 ∣ w) (hc : 0 < c)
    (hpc : ¬ 37 ∣ c) (hf : w.totient = 37^r*(37-1)*c.totient)
    (he : r+s = 3)
    (absent_149 : ¬ 149 ∣ c)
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
  have cop_66420773 : Nat.Coprime (149*445777) c := Nat.coprime_mul_iff_left.mpr
    ⟨prime_149.coprime_iff_not_dvd.mpr absent_149, cop_445777⟩
  have phi_66420773 : (66420773 : ℕ).totient = 65646288 := by
    change ((149 : ℕ)*445777).totient = _
    rw [Nat.totient_mul (by decide : Nat.Coprime 149 445777), Nat.totient_prime prime_149, phi_445777]
  exact hn.top_block_not_coprime (x := 66420773) (h := 1) prime_37 hw hc hpc hf
    (by decide) (by decide) (by decide) (by decide) mult_1
    (by rw [phi_66420773, he]; decide) cop_66420773

#print axioms exclude_149_223_1999

theorem exclude_223_5477 {s w r c : ℕ}
    (hn : Counterexample (37^(s+1)*w)) (hw : ¬ 37 ∣ w) (hc : 0 < c)
    (hpc : ¬ 37 ∣ c) (hf : w.totient = 37^r*(37-1)*c.totient)
    (he : r+s = 3)
    (absent_223 : ¬ 223 ∣ c)
    (absent_5477 : ¬ 5477 ∣ c)
    : False := by
  have cop_5477 := prime_5477.coprime_iff_not_dvd.mpr absent_5477
  have phi_5477 := Nat.totient_prime prime_5477
  have cop_1221371 : Nat.Coprime (223*5477) c := Nat.coprime_mul_iff_left.mpr
    ⟨prime_223.coprime_iff_not_dvd.mpr absent_223, cop_5477⟩
  have phi_1221371 : (1221371 : ℕ).totient = 1215672 := by
    change ((223 : ℕ)*5477).totient = _
    rw [Nat.totient_mul (by decide : Nat.Coprime 223 5477), Nat.totient_prime prime_223, phi_5477]
  exact hn.top_block_not_coprime (x := 1221371) (h := 54) prime_37 hw hc hpc hf
    (by decide) (by decide) (by decide) (by decide) mult_54
    (by rw [phi_1221371, he]; decide) cop_1221371

#print axioms exclude_223_5477

theorem exclude_1999_5477 {s w r c : ℕ}
    (hn : Counterexample (37^(s+1)*w)) (hw : ¬ 37 ∣ w) (hc : 0 < c)
    (hpc : ¬ 37 ∣ c) (hf : w.totient = 37^r*(37-1)*c.totient)
    (he : r+s = 3)
    (absent_1999 : ¬ 1999 ∣ c)
    (absent_5477 : ¬ 5477 ∣ c)
    : False := by
  have cop_5477 := prime_5477.coprime_iff_not_dvd.mpr absent_5477
  have phi_5477 := Nat.totient_prime prime_5477
  have cop_10948523 : Nat.Coprime (1999*5477) c := Nat.coprime_mul_iff_left.mpr
    ⟨prime_1999.coprime_iff_not_dvd.mpr absent_1999, cop_5477⟩
  have phi_10948523 : (10948523 : ℕ).totient = 10941048 := by
    change ((1999 : ℕ)*5477).totient = _
    rw [Nat.totient_mul (by decide : Nat.Coprime 1999 5477), Nat.totient_prime prime_1999, phi_5477]
  exact hn.top_block_not_coprime (x := 10948523) (h := 6) prime_37 hw hc hpc hf
    (by decide) (by decide) (by decide) (by decide) mult_6
    (by rw [phi_10948523, he]; decide) cop_10948523

#print axioms exclude_1999_5477

theorem exclude_223_1999_5477 {s w r c : ℕ}
    (hn : Counterexample (37^(s+1)*w)) (hw : ¬ 37 ∣ w) (hc : 0 < c)
    (hpc : ¬ 37 ∣ c) (hf : w.totient = 37^r*(37-1)*c.totient)
    (he : r+s = 4)
    (absent_223 : ¬ 223 ∣ c)
    (absent_1999 : ¬ 1999 ∣ c)
    (absent_5477 : ¬ 5477 ∣ c)
    : False := by
  have cop_5477 := prime_5477.coprime_iff_not_dvd.mpr absent_5477
  have phi_5477 := Nat.totient_prime prime_5477
  have cop_10948523 : Nat.Coprime (1999*5477) c := Nat.coprime_mul_iff_left.mpr
    ⟨prime_1999.coprime_iff_not_dvd.mpr absent_1999, cop_5477⟩
  have phi_10948523 : (10948523 : ℕ).totient = 10941048 := by
    change ((1999 : ℕ)*5477).totient = _
    rw [Nat.totient_mul (by decide : Nat.Coprime 1999 5477), Nat.totient_prime prime_1999, phi_5477]
  have cop_2441520629 : Nat.Coprime (223*10948523) c := Nat.coprime_mul_iff_left.mpr
    ⟨prime_223.coprime_iff_not_dvd.mpr absent_223, cop_10948523⟩
  have phi_2441520629 : (2441520629 : ℕ).totient = 2428912656 := by
    change ((223 : ℕ)*10948523).totient = _
    rw [Nat.totient_mul (by decide : Nat.Coprime 223 10948523), Nat.totient_prime prime_223, phi_10948523]
  exact hn.top_block_not_coprime (x := 2441520629) (h := 1) prime_37 hw hc hpc hf
    (by decide) (by decide) (by decide) (by decide) mult_1
    (by rw [phi_2441520629, he]; decide) cop_2441520629

#print axioms exclude_223_1999_5477

end Carmichael.TopBlocks37
