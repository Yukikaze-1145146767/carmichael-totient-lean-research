import TopBlockSearch.P127.Facts

namespace Carmichael.TopBlocks127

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

end Carmichael.TopBlocks127
