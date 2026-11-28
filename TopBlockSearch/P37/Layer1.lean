import TopBlockSearch.P37.Facts

namespace Carmichael.TopBlocks37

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

end Carmichael.TopBlocks37
