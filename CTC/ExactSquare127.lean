import TopBlockSearch.P127.Layer1

namespace Carmichael

namespace LeastCounterexample

private theorem seven_cube_37339 {n : ℕ} (hn : LeastCounterexample n)
    (h7cube : 7 ^ 3 ∣ n) (h127 : 127 ∣ n) : 37339 ^ 2 ∣ n := by
  have hp127 : Nat.Prime 127 := by decide
  have h3 : Nat.Prime 3 := by decide
  have h7 : Nat.Prime 7 := by decide
  have h127sq : 127 ^ 2 ∣ n := hn.prime_square_dvd hp127 h127
  have h3n : 3 ∣ n := by
    have hs := hn.predecessor_support hp127 h127
    exact hs 3 h3 (by decide)
  have h7n : 7 ∣ n := by
    have hs := hn.predecessor_support hp127 h127
    exact hs 7 h7 (by decide)
  have h9 : 9 ∣ n := hn.prime_square_dvd h3 h3n
  have h49 : 49 ∣ n := hn.prime_square_dvd h7 h7n
  have h4 : 4 ∣ n := hn.1.four_dvd
  let e : ℕ := 3 * 49 * 127
  have he : 4 * e ∣ n := by
    have h349 : 3 * 49 ∣ n :=
      (by decide : Nat.Coprime 3 49).mul_dvd_of_dvd_of_dvd h3n h49
    have h349127 : (3 * 49) * 127 ∣ n :=
      (by decide : Nat.Coprime (3 * 49) 127).mul_dvd_of_dvd_of_dvd h349 h127
    exact (by decide : Nat.Coprime 4 ((3 * 49) * 127)).mul_dvd_of_dvd_of_dvd
      h4 h349127
  obtain ⟨t, ht⟩ := he
  have hnde : n = 4 * (e * t) := by
    rw [ht]
    dsimp [e]
    ring
  have extra_one {q : ℕ} (hq : q.Prime) (hqe : q ∣ e)
      (hq2 : q ^ 2 ∣ n) (hqe2 : ¬ q ^ 2 ∣ e) (hq4 : ¬ q ∣ 4) : q ∣ t := by
    obtain ⟨k, hk⟩ := hqe
    have hqk : ¬ q ∣ k := by
      intro hqk
      apply hqe2
      obtain ⟨v, hv⟩ := hqk
      refine ⟨v, ?_⟩
      rw [hk, hv]
      ring
    have hq4kt : q ∣ 4 * (k * t) := by
      obtain ⟨v, hv⟩ := hq2
      refine ⟨v, ?_⟩
      apply Nat.eq_of_mul_eq_mul_left hq.pos
      calc
        q * (4 * (k * t)) = 4 * (e * t) := by rw [hk]; ring
        _ = n := hnde.symm
        _ = q ^ 2 * v := hv
        _ = q * (q * v) := by ring
    rcases hq.dvd_mul.mp hq4kt with hq4' | hqkt
    · exact (hq4 hq4').elim
    · rcases hq.dvd_mul.mp hqkt with hqk' | hqt
      · exact (hqk hqk').elim
      · exact hqt
  have extra_two {q : ℕ} (hq : q.Prime) (hqe : q ^ 2 ∣ e)
      (hq3 : q ^ 3 ∣ n) (hqe3 : ¬ q ^ 3 ∣ e) (hq4 : ¬ q ∣ 4) : q ∣ t := by
    obtain ⟨k, hk⟩ := hqe
    have hqk : ¬ q ∣ k := by
      intro hqk
      apply hqe3
      obtain ⟨v, hv⟩ := hqk
      refine ⟨v, ?_⟩
      rw [hk, hv]
      ring
    have hq4kt : q ∣ 4 * (k * t) := by
      obtain ⟨v, hv⟩ := hq3
      refine ⟨v, ?_⟩
      apply Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos 2)
      calc
        q ^ 2 * (4 * (k * t)) = 4 * (e * t) := by rw [hk]; ring
        _ = n := hnde.symm
        _ = q ^ 3 * v := hv
        _ = q ^ 2 * (q * v) := by ring
    rcases hq.dvd_mul.mp hq4kt with hq4' | hqkt
    · exact (hq4 hq4').elim
    · rcases hq.dvd_mul.mp hqkt with hqk' | hqt
      · exact (hqk hqk').elim
      · exact hqt
  have hsupport : PrimeSupportLE e t := by
    intro q hq hqe
    have hqcases : q = 3 ∨ q = 7 ∨ q = 127 := by
      rcases hq.dvd_mul.mp hqe with hq349' | hq127'
      · rcases hq.dvd_mul.mp hq349' with hq3' | hq49'
        · exact Or.inl ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp hq3' |>.resolve_left hq.ne_one)
        · have hq49pow : q ∣ 7 ^ 2 := by simpa [show (49 : ℕ) = 7 ^ 2 by decide] using hq49'
          have hq7' : q ∣ 7 := hq.dvd_of_dvd_pow hq49pow
          exact Or.inr (Or.inl ((Nat.dvd_prime (by decide : Nat.Prime 7)).mp hq7' |>.resolve_left hq.ne_one))
      · exact Or.inr (Or.inr ((Nat.dvd_prime (by decide : Nat.Prime 127)).mp hq127' |>.resolve_left hq.ne_one))
    rcases hqcases with rfl | rfl | rfl
    · exact extra_one (by decide) (by decide) h9 (by decide) (by decide)
    · exact extra_two (by decide) (by decide) h7cube (by decide) (by decide)
    · exact extra_one (by decide) (by decide) h127sq (by decide) (by decide)
  have htodd : Odd t := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    intro ht2
    apply hn.not_eight_dvd
    obtain ⟨v, hv⟩ := ht2
    refine ⟨e * v, ?_⟩
    rw [hnde, hv]
    dsimp [e]
    ring
  have hcop : Nat.Coprime 4 (e * t) := by
    apply Nat.coprime_mul_iff_right.mpr
    refine ⟨?_, ?_⟩
    · decide
    · have h2t : Nat.Coprime 2 t :=
        Nat.prime_two.coprime_iff_not_dvd.mpr htodd.not_two_dvd_nat
      simpa [show (4 : ℕ) = 2 ^ 2 by decide] using h2t.pow_left 2
  have h37339 : 37339 ∣ n := by
    apply hn.1.generated_prime_dvd hnde hcop hsupport
      (by rw [show (4 : ℕ).totient = 2 by decide]; norm_num [e])
      TopBlocks127.prime_37339
  exact hn.prime_square_dvd TopBlocks127.prime_37339 h37339

private theorem exact_127_square_37339 {n : ℕ} (hn : LeastCounterexample n)
    (h127sq : 127 ^ 2 ∣ n) (h127cube : ¬ 127 ^ 3 ∣ n)
    (h7cube : ¬ 7 ^ 3 ∣ n) : 37339 ^ 2 ∣ n := by
  have hp127 : Nat.Prime 127 := by decide
  have h7 : Nat.Prime 7 := by decide
  have h3 : Nat.Prime 3 := by decide
  have h127 : 127 ∣ n := dvd_trans (by decide : 127 ∣ 127 ^ 2) h127sq
  have hs127 := hn.predecessor_support hp127 h127
  have h7n : 7 ∣ n := hs127 7 h7 (by decide)
  have h3n : 3 ∣ n := hs127 3 h3 (by decide)
  have h9 : 9 ∣ n := hn.prime_square_dvd h3 h3n
  have h49 : 49 ∣ n := hn.prime_square_dvd h7 h7n
  have h4 : 4 ∣ n := hn.1.four_dvd
  obtain ⟨w, hwform⟩ := h127sq
  have hw : ¬ 127 ∣ w := by
    intro hw
    apply h127cube
    obtain ⟨v, hv⟩ := hw
    refine ⟨v, ?_⟩
    rw [hwform, hv]
    ring
  have h49w : 49 ∣ w := by
    apply (by decide : Nat.Coprime 49 (127 ^ 2)).dvd_of_dvd_mul_left
    rw [← hwform]
    exact h49
  have h9w : 9 ∣ w := by
    apply (by decide : Nat.Coprime 9 (127 ^ 2)).dvd_of_dvd_mul_left
    rw [← hwform]
    exact h9
  have h441w : 49 * 9 ∣ w :=
    (by decide : Nat.Coprime 49 9).mul_dvd_of_dvd_of_dvd h49w h9w
  obtain ⟨u, huw⟩ := h441w
  have hu7 : ¬ 7 ∣ u := by
    intro hu7
    apply h7cube
    obtain ⟨v, hv⟩ := hu7
    refine ⟨127 ^ 2 * 9 * v, ?_⟩
    rw [hwform, huw, hv]
    ring
  have hupos : 0 < u := by
    have hpos : 0 < 127 ^ 2 * (49 * 9 * u) := by
      rw [← huw, ← hwform]
      exact hn.1.1
    have hpos1 : 0 < 49 * (9 * u) := by
      simpa [Nat.mul_assoc] using Nat.pos_of_mul_pos_left hpos
    have hpos2 : 0 < 9 * u := Nat.pos_of_mul_pos_left hpos1
    exact Nat.pos_of_mul_pos_left hpos2
  have h49u : Nat.Coprime 49 u := by
    have h7u : Nat.Coprime 7 u :=
      (by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr hu7
    simpa [show (49 : ℕ) = 7 ^ 2 by decide] using h7u.pow_left 2
  have h49_9u : Nat.Coprime 49 (9 * u) :=
    Nat.coprime_mul_iff_right.mpr ⟨by decide, h49u⟩
  have hphi : (49 * 9 * u).totient = 126 * (3 * u).totient := by
    rw [show 49 * 9 * u = 49 * (9 * u) by ring, Nat.totient_mul h49_9u]
    rw [show (49 : ℕ).totient = 42 by decide,
      show 9 * u = 3 * (3 * u) by ring,
      Nat.totient_mul_of_prime_of_dvd (by decide : Nat.Prime 3) (dvd_mul_right 3 u)]
    ring
  have hc : 0 < 3 * u := by positivity
  have hpc : ¬ 127 ∣ 3 * u := by
    intro hcu
    apply hw
    rw [huw]
    exact dvd_trans hcu ⟨49 * 3, by ring⟩
  have hblock : Counterexample (127 ^ (1 + 1) * w) := by
    rw [show (127 : ℕ) ^ (1 + 1) = 127 ^ 2 by decide, ← hwform]
    exact hn.1
  have h373c : 37339 ∣ 3 * u := by
    by_contra h373c
    exact TopBlocks127.exclude_37339 (s := 1) (w := w) (r := 0) (c := 3 * u)
      hblock hw hc hpc (by
      rw [huw, hphi]
      norm_num) (by decide) h373c
  have hcu : 3 * u ∣ n := by
    rw [hwform, huw]
    exact ⟨127 ^ 2 * 49 * 3, by ring⟩
  have h373n : 37339 ∣ n := dvd_trans h373c hcu
  exact hn.prime_square_dvd TopBlocks127.prime_37339 h373n

private theorem seven_square_3557 {n : ℕ} (hn : LeastCounterexample n)
    (h7sq : 7 ^ 2 ∣ n) (h7cube : ¬ 7 ^ 3 ∣ n) (h127 : 127 ∣ n) :
    3557 ^ 2 ∣ n := by
  have hp127 : Nat.Prime 127 := by decide
  have h127sq : 127 ^ 2 ∣ n := hn.prime_square_dvd hp127 h127
  have h4 : 4 ∣ n := hn.1.four_dvd
  have h8 : ¬ 8 ∣ n := hn.not_eight_dvd
  have h196 : 196 ∣ n := by
    exact (by decide : Nat.Coprime 4 49).mul_dvd_of_dvd_of_dvd h4 h7sq
  obtain ⟨z, hnz⟩ := h196
  have hzpos : 0 < z := by
    have : 0 < 196 * z := by rw [← hnz]; exact hn.1.1
    exact Nat.pos_of_mul_pos_left this
  have hz127sq : 127 ^ 2 ∣ z := by
    apply (by decide : Nat.Coprime (127 ^ 2) 196).dvd_of_dvd_mul_left
    rw [← hnz]
    exact h127sq
  have h3z : 3 ∣ z := by
    have h3n : 3 ∣ n := by
      have hs := hn.predecessor_support hp127 h127
      exact hs 3 (by decide) (by decide)
    apply (by decide : Nat.Coprime 3 196).dvd_of_dvd_mul_left
    rw [← hnz]
    exact h3n
  have hzodd : Odd z := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    intro hz2
    apply h8
    obtain ⟨v, hv⟩ := hz2
    refine ⟨49 * v, ?_⟩
    rw [hnz, hv]
    ring
  have hz7 : ¬ 7 ∣ z := by
    intro hz7
    apply h7cube
    obtain ⟨v, hv⟩ := hz7
    refine ⟨4 * v, ?_⟩
    rw [hnz, hv]
    ring
  have hz127 : 127 ∣ z := dvd_trans (by decide : 127 ∣ 127 ^ 2) hz127sq
  obtain ⟨t, hzt⟩ := hz127
  have htpos : 0 < t := by
    have htprod : 0 < 127 * t := by rw [← hzt]; exact hzpos
    exact Nat.pos_of_mul_pos_left htprod
  have h127t : 127 ∣ t := by
    obtain ⟨v, hv⟩ := hz127sq
    refine ⟨v, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left hp127.pos
    calc
      127 * t = z := hzt.symm
      _ = 127 ^ 2 * v := hv
      _ = 127 * (127 * v) := by ring
  have h3t : 3 ∣ t := by
    apply (by decide : Nat.Coprime 3 127).dvd_of_dvd_mul_left
    rw [← hzt]
    exact h3z
  have prime_3557 : Nat.Prime 3557 :=
    prime_of_trialInterval (n := 3557) (k := 5) (by decide) (by decide) (by decide) (by decide)
  have htn : t ∣ n := by
    rw [hnz, hzt]
    exact ⟨196 * 127, by ring⟩
  have h3557 : 3557 ∣ n := by
    by_contra h3557n
    have h3557t : ¬ 3557 ∣ t := by
      intro h
      exact h3557n (dvd_trans h htn)
    have h3557_3t : Nat.Coprime 3557 (3 * t) := by
      apply Nat.coprime_mul_iff_right.mpr
      refine ⟨?_, ?_⟩
      · exact prime_3557.coprime_iff_not_dvd.mpr (by decide)
      · exact prime_3557.coprime_iff_not_dvd.mpr h3557t
    have h4z : Nat.Coprime 4 z := by
      have h2z : Nat.Coprime 2 z :=
        Nat.prime_two.coprime_iff_not_dvd.mpr hzodd.not_two_dvd_nat
      simpa [show (4 : ℕ) = 2 ^ 2 by decide] using h2z.pow_left 2
    have h49z : Nat.Coprime 49 z := by
      have h7z : Nat.Coprime 7 z :=
        (by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr hz7
      simpa [show (49 : ℕ) = 7 ^ 2 by decide] using h7z.pow_left 2
    have h196z : Nat.Coprime 196 z := by
      simpa [show (196 : ℕ) = 4 * 49 by decide] using
        (Nat.coprime_mul_iff_left.mpr ⟨h4z, h49z⟩ : Nat.Coprime (4 * 49) z)
    have hphi : (3 * 3557 * t).totient = n.totient := by
      have hphi196 : (196 : ℕ).totient = 84 := by decide
      calc
        (3 * 3557 * t).totient = 3 * 3556 * t.totient := by
          rw [show 3 * 3557 * t = 3557 * (3 * t) by ring,
            Nat.totient_mul h3557_3t, Nat.totient_prime prime_3557,
            Nat.totient_mul_of_prime_of_dvd (by decide : Nat.Prime 3) h3t]
          norm_num
          ring
        _ = 84 * (127 * t.totient) := by norm_num; ring
        _ = 84 * (127 * t).totient := by
          rw [Nat.totient_mul_of_prime_of_dvd hp127 h127t]
        _ = 84 * z.totient := by rw [← hzt]
        _ = (196 * z).totient := by
          rw [Nat.totient_mul h196z, hphi196]
        _ = n.totient := by rw [hnz]
    apply h3557n
    have heq := hn.1.unique (by positivity : 0 < 3 * 3557 * t) hphi
    rw [← heq]
    exact ⟨3 * t, by ring⟩
  exact hn.prime_square_dvd prime_3557 h3557

theorem exact_square_127 {n : ℕ} (hn : LeastCounterexample n)
    (h127sq : 127 ^ 2 ∣ n) (h127cube : ¬ 127 ^ 3 ∣ n) : 37339 ^ 2 ∣ n := by
  have h127 : 127 ∣ n := dvd_trans (by decide : 127 ∣ 127 ^ 2) h127sq
  by_cases h7cube : 7 ^ 3 ∣ n
  · exact seven_cube_37339 hn h7cube h127
  · exact exact_127_square_37339 hn h127sq h127cube h7cube

theorem prime_127_dichotomy {n : ℕ} (hn : LeastCounterexample n)
    (h127 : 127 ∣ n) :
    3557 ^ 2 ∣ n ∨ 37339 ^ 2 ∣ n := by
  have h7sq : 7 ^ 2 ∣ n := by
    apply hn.prime_square_dvd (by decide : Nat.Prime 7)
    exact hn.predecessor_support (by decide : Nat.Prime 127) h127 7 (by decide) (by decide)
  by_cases h7cube : 7 ^ 3 ∣ n
  · exact Or.inr (seven_cube_37339 hn h7cube h127)
  · exact Or.inl (seven_square_3557 hn h7sq h7cube h127)

end LeastCounterexample

end Carmichael

#print axioms Carmichael.LeastCounterexample.exact_square_127
#print axioms Carmichael.LeastCounterexample.prime_127_dichotomy
