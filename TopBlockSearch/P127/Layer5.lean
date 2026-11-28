import TopBlockSearch.P127.Facts

namespace Carmichael.TopBlocks127

theorem exclude_870967_602224603 {s w r c : ℕ}
    (hn : Counterexample (127^(s+1)*w)) (hw : ¬ 127 ∣ w) (hc : 0 < c)
    (hpc : ¬ 127 ∣ c) (hf : w.totient = 127^r*(127-1)*c.totient)
    (he : r+s = 5)
    (absent_870967 : ¬ 870967 ∣ c)
    (absent_602224603 : ¬ 602224603 ∣ c)
    : False := by
  have cop_602224603 := prime_602224603.coprime_iff_not_dvd.mpr absent_602224603
  have phi_602224603 := Nat.totient_prime prime_602224603
  have cop_524517755801101 : Nat.Coprime (870967*602224603) c := Nat.coprime_mul_iff_left.mpr
    ⟨prime_870967.coprime_iff_not_dvd.mpr absent_870967, cop_602224603⟩
  have phi_524517755801101 : (524517755801101 : ℕ).totient = 524517152705532 := by
    change ((870967 : ℕ)*602224603).totient = _
    rw [Nat.totient_mul (by decide : Nat.Coprime 870967 602224603), Nat.totient_prime prime_870967, phi_602224603]
  exact hn.top_block_not_coprime (x := 524517755801101) (h := 1) prime_127 hw hc hpc hf
    (by decide) (by decide) (by decide) (by decide) mult_1
    (by rw [phi_524517755801101, he]; decide) cop_524517755801101

#print axioms exclude_870967_602224603

end Carmichael.TopBlocks127
