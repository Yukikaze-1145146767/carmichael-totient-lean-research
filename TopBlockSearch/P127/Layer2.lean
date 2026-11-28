import TopBlockSearch.P127.Facts

namespace Carmichael.TopBlocks127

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

end Carmichael.TopBlocks127
