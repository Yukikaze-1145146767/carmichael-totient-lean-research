import CTC.ReplacementDescent

namespace Carmichael

/-- 保留减一项的全部素因子时，将较小方程的原像提升到原目标值。 -/
theorem prime_predecessor_lift_totient {p a c : ℕ}
    (hp : p.Prime) (hpa : p ∣ a) (hpc : ¬ p ∣ c)
    (hs : PrimeSupportLE (p - 1) c)
    (hphi : ((p - 1) * c).totient = a.totient) :
    (p ^ 2 * c).totient = (p * a).totient := by
  calc
    (p ^ 2 * c).totient = (p * (p * c)).totient := by congr 1; ring
    _ = p * (p * c).totient :=
      Nat.totient_mul_of_prime_of_dvd hp (dvd_mul_right p c)
    _ = p * ((p - 1) * c.totient) := by
      rw [Nat.totient_mul_of_prime_of_not_dvd hp hpc]
    _ = p * ((p - 1) * c).totient := by
      rw [totient_mul_of_prime_support hs]
    _ = (p * a).totient := by
      rw [hphi, Nat.totient_mul_of_prime_of_dvd hp hpa]

/-- 立方分支的其他原像不能保有提升公式所需的全部素数幂。 -/
theorem Counterexample.factor_fiber_predecessor_budget {p a b : ℕ}
    (hn : Counterexample (p * a)) (hp : p.Prime) (hsqa : p ^ 2 ∣ a)
    (hb : 0 < b) (hne : b ≠ a) (hphi : b.totient = a.totient) :
    ¬ (p - 1) * supportRadical (p - 1).primeFactors ∣ b := by
  have hpa : p ∣ a := dvd_trans (by exact ⟨p, by ring⟩ : p ∣ p ^ 2) hsqa
  have hpb := hn.factor_fiber_avoids_prime hp hpa hb hne hphi
  rintro ⟨t, hbt⟩
  let c := supportRadical (p - 1).primeFactors * t
  have hbc : b = (p - 1) * c := by dsimp [c]; rw [hbt]; ring
  have hmulpos : 0 < (p - 1) * c := by rw [← hbc]; exact hb
  have hc : 0 < c := Nat.pos_of_mul_pos_left hmulpos
  have hpc : ¬ p ∣ c := by
    intro h
    apply hpb
    rw [hbc]
    exact dvd_mul_of_dvd_right h (p - 1)
  have hpredpos : 0 < p - 1 := by have := hp.two_le; omega
  have hs : PrimeSupportLE (p - 1) c := by
    intro q hq hqd
    have hmem := hq.mem_primeFactors hqd hpredpos.ne'
    have hrad : q ∣ supportRadical (p - 1).primeFactors := by
      apply Nat.dvd_of_mem_primeFactors
      rw [primeFactors_supportRadical (fun _ h => Nat.prime_of_mem_primeFactors h)]
      exact hmem
    exact dvd_mul_of_dvd_left hrad t
  have hphi' : ((p - 1) * c).totient = a.totient := by rw [← hbc]; exact hphi
  have heq : p ^ 2 * c = p * a := hn.unique
    (Nat.mul_pos (pow_pos hp.pos 2) hc)
    (prime_predecessor_lift_totient hp hpa hpc hs hphi')
  obtain ⟨u, hu⟩ := hsqa
  have hcu : c = p * u := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2)
    calc
      p ^ 2 * c = p * a := heq
      _ = p ^ 2 * (p * u) := by rw [hu]; ring
  exact hpc ⟨u, hcu⟩

theorem Counterexample.three_factor_fiber_not_four_dvd {a b : ℕ}
    (hn : Counterexample (3 * a)) (h9 : 9 ∣ a)
    (hb : 0 < b) (hne : b ≠ a) (hphi : b.totient = a.totient) : ¬ 4 ∣ b := by
  have h := hn.factor_fiber_predecessor_budget (by decide : Nat.Prime 3)
    (by simpa using h9) hb hne hphi
  have heq : (3 - 1) * supportRadical (3 - 1).primeFactors = 4 := by decide +kernel
  rwa [heq] at h

/-- 27 整除最小反例时，较小方程有一个不含 3 的奇原像和更大的外部素数。 -/
theorem LeastCounterexample.three_cube_odd_descent {n : ℕ}
    (hn : LeastCounterexample n) (h27 : 27 ∣ n) :
    ∃ a b q : ℕ, n = 3 * a ∧ 0 < a ∧ 9 ∣ a ∧
      0 < b ∧ Odd b ∧ ¬ 3 ∣ b ∧ b.totient = a.totient ∧
      q.Prime ∧ q ∣ b ∧ ¬ q ∣ n ∧ ¬ q ^ 2 ∣ b ∧ 3 ∣ q - 1 ∧ 3 < q := by
  obtain ⟨a, k, q, hna, ha, h9, hk, hkne, hkphi, h3k,
    hq, hqk, hqn, hqsq, h3q, hqgt⟩ :=
      hn.prime_cube_descent (by decide : Nat.Prime 3) (by simpa using h27)
  have hN : Counterexample (3 * a) := by rw [← hna]; exact hn.1
  have h4 := hN.three_factor_fiber_not_four_dvd (by simpa using h9) hk hkne hkphi
  have hex : ∃ b : ℕ, 0 < b ∧ Odd b ∧ (k = b ∨ k = 2 * b) := by
    by_cases h2 : 2 ∣ k
    · obtain ⟨b, hkb⟩ := h2
      refine ⟨b, by omega, ?_, Or.inr hkb⟩
      rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
      rintro ⟨u, hu⟩
      exact h4 ⟨u, by omega⟩
    · exact ⟨k, hk, by rwa [← Nat.not_even_iff_odd, even_iff_two_dvd], Or.inl rfl⟩
  obtain ⟨b, hb, hbo, hkb⟩ := hex
  have hbk : b ∣ k := by
    rcases hkb with h | h
    · rw [h]
    · rw [h]; exact dvd_mul_left b 2
  have h3b : ¬ 3 ∣ b := fun h => h3k (dvd_trans h hbk)
  have hbphi : b.totient = a.totient := by
    rcases hkb with h | h
    · rwa [h] at hkphi
    · rw [h, Nat.totient_two_mul_of_odd hbo] at hkphi
      exact hkphi
  have hqb : q ∣ b := by
    rcases hkb with h | h
    · rwa [h] at hqk
    · rw [h] at hqk
      rcases hq.dvd_mul.mp hqk with hq2 | hqb
      · have := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) hq2
        omega
      · exact hqb
  exact ⟨a, b, q, hna, ha, by simpa using h9, hb, hbo, h3b, hbphi,
    hq, hqb, hqn, fun h => hqsq (dvd_trans h hbk), h3q, hqgt⟩

/-- 奇原像及其两倍与原输入不同，因此较小目标值至少有三个原像。 -/
theorem LeastCounterexample.three_cube_lower_fiber_card {n : ℕ}
    (hn : LeastCounterexample n) (h27 : 27 ∣ n) :
    ∃ a : ℕ, n = 3 * a ∧ 3 ≤ (inverseTotient a.totient).card := by
  obtain ⟨a, b, q, hna, ha, h9, hb, hbo, h3b, hbphi, _⟩ :=
    hn.three_cube_odd_descent h27
  have h3a : 3 ∣ a := dvd_trans (by decide : 3 ∣ (9 : ℕ)) h9
  have hab : a ≠ b := fun h => h3b (h ▸ h3a)
  have ha2b : a ≠ 2 * b := by
    intro h
    have h3 : Nat.Prime 3 := by decide
    have h3prod : 3 ∣ 2 * b := h ▸ h3a
    exact h3b ((h3.dvd_mul.mp h3prod).resolve_left (by decide))
  have hb2b : b ≠ 2 * b := by omega
  have hcard : ({a, b, 2 * b} : Finset ℕ).card = 3 := by
    simp [hab, ha2b, hb2b]
  have hsub : ({a, b, 2 * b} : Finset ℕ) ⊆ inverseTotient a.totient := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    apply (mem_inverseTotient (Nat.totient_pos.mpr ha)).mpr
    rcases hx with rfl | rfl | rfl
    · exact ⟨ha, rfl⟩
    · exact ⟨hb, hbphi⟩
    · exact ⟨by omega, (Nat.totient_two_mul_of_odd hbo).trans hbphi⟩
  exact ⟨a, hna, by simpa only [hcard] using Finset.card_le_card hsub⟩

end Carmichael

#print axioms Carmichael.prime_predecessor_lift_totient
#print axioms Carmichael.Counterexample.factor_fiber_predecessor_budget
#print axioms Carmichael.Counterexample.three_factor_fiber_not_four_dvd
#print axioms Carmichael.LeastCounterexample.three_cube_odd_descent
#print axioms Carmichael.LeastCounterexample.three_cube_lower_fiber_card
