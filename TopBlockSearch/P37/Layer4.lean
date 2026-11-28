import TopBlockSearch.P37.Facts

namespace Carmichael.TopBlocks37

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
