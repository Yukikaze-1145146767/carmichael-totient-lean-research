import TopBlockSearch.P127.Facts

namespace Carmichael.TopBlocks127

theorem exclude_2287_1806673807 {s w r c : ℕ}
    (hn : Counterexample (127^(s+1)*w)) (hw : ¬ 127 ∣ w) (hc : 0 < c)
    (hpc : ¬ 127 ∣ c) (hf : w.totient = 127^r*(127-1)*c.totient)
    (he : r+s = 4)
    (absent_2287 : ¬ 2287 ∣ c)
    (absent_1806673807 : ¬ 1806673807 ∣ c)
    : False := by
  have cop_1806673807 := prime_1806673807.coprime_iff_not_dvd.mpr absent_1806673807
  have phi_1806673807 := Nat.totient_prime prime_1806673807
  have cop_4131862996609 : Nat.Coprime (2287*1806673807) c := Nat.coprime_mul_iff_left.mpr
    ⟨prime_2287.coprime_iff_not_dvd.mpr absent_2287, cop_1806673807⟩
  have phi_4131862996609 : (4131862996609 : ℕ).totient = 4130056320516 := by
    change ((2287 : ℕ)*1806673807).totient = _
    rw [Nat.totient_mul (by decide : Nat.Coprime 2287 1806673807), Nat.totient_prime prime_2287, phi_1806673807]
  exact hn.top_block_not_coprime (x := 4131862996609) (h := 1) prime_127 hw hc hpc hf
    (by decide) (by decide) (by decide) (by decide) mult_1
    (by rw [phi_4131862996609, he]; decide) cop_4131862996609

#print axioms exclude_2287_1806673807

end Carmichael.TopBlocks127
