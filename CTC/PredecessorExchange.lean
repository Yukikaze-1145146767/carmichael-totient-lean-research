import CTC.MinimalCounterexample

namespace Carmichael

/-- Every squarefree divisor of the predecessor can be used as a coefficient
when exchanging the full power of a prime. -/
theorem LeastCounterexample.squarefree_predecessor_exchange {n r k w e q : ℕ}
    (hn : LeastCounterexample n) (hr : r.Prime) (hform : n = r^(k+1)*w)
    (hrw : ¬ r ∣ w) (he : ∀ s : ℕ, s.Prime → s ∣ e → ¬ s^2 ∣ e) (hed : e ∣ r-1)
    (hq : q.Prime) (hval : q = 1 + e * (r-1) * r^k) : q^2 ∣ n := by
  have hw : w ≠ 0 := fun h => hrw (h ▸ dvd_zero r)
  have he0 : e ≠ 0 := by
    rintro rfl
    exact he 2 Nat.prime_two (dvd_zero _) (dvd_zero _)
  have hrn : r ∣ n := hform ▸ dvd_mul_of_dvd_left (dvd_pow_self r (by omega)) w
  have hsquare (s : ℕ) (hs : s.Prime) (hse : s ∣ e) : s^2 ∣ w := by
    have hpred := dvd_trans hse hed
    have hsr : s ≠ r := by
      have hr2 := hr.two_le
      have := Nat.le_of_dvd (show 0 < r-1 by omega) hpred
      omega
    have hn2 := hn.prime_square_dvd hs (hn.predecessor_support hr hrn s hs hpred)
    rw [hform] at hn2
    exact (((Nat.coprime_primes hs hr).mpr hsr).pow 2 (k+1)).dvd_of_dvd_mul_left hn2
  have hew : e^2 ∣ w := by
    apply (Nat.factorization_le_iff_dvd (pow_ne_zero _ he0) hw).mp
    intro s
    by_cases hzero : e.factorization s = 0
    · simp [Nat.factorization_pow, hzero]
    · have hsupp : s ∈ e.primeFactors := Finsupp.mem_support_iff.mpr hzero
      obtain ⟨hs, hse, _⟩ := Nat.mem_primeFactors.mp hsupp
      have hone : e.factorization s = 1 := by
        by_contra h
        apply he s hs hse
        apply (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hs.ne_zero) he0).mp
        intro j
        by_cases hj : s = j
        · subst j; simpa [hs.factorization_pow] using (show 2 ≤ e.factorization s by omega)
        · simp [hs.factorization_pow, hj]
      have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hs.ne_zero) hw).mpr
        (hsquare s hs hse) s
      simpa [Nat.factorization_pow, hone, hs.factorization] using hle
  obtain ⟨v, hv⟩ := hew
  apply hn.prime_square_dvd hq
  apply hn.1.generated_prime_dvd (d := r^(k+1)) (e := e) (t := e*v)
  · rw [hform, hv]; ring
  · rw [show e*(e*v) = w by rw [hv]; ring]
    exact (hr.coprime_iff_not_dvd.mpr hrw).pow_left _
  · exact fun _ _ h => dvd_mul_of_dvd_left h v
  · rw [hval, Nat.totient_prime_pow_succ hr]; ring
  · exact hq

private def noDivisor (n : ℕ) : ℕ → ℕ → Bool
  | 0, a => n % a != 0
  | d+1, a => noDivisor n d a && noDivisor n d (a+2^d)

private theorem noDivisor_spec {n d a s : ℕ} (h : noDivisor n d a = true)
    (hlo : a ≤ s) (hhi : s < a+2^d) : ¬ s ∣ n := by
  induction d generalizing a with
  | zero =>
    simp only [pow_zero] at hhi
    have heq : s = a := by omega
    subst s
    simpa [noDivisor, Nat.dvd_iff_mod_eq_zero] using h
  | succ d ih =>
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
    rw [pow_succ] at hhi
    by_cases hs : s < a+2^d
    · exact ih hl hlo hs
    · exact ih hr (by omega) (by omega)

theorem LeastCounterexample.exact_seven_ninth_power {n w : ℕ} (hn : LeastCounterexample n)
    (h : n = 7^9*w) (hw : ¬ 7 ∣ w) : 207532837^2 ∣ n := by
  refine hn.squarefree_predecessor_exchange (r := 7) (k := 8) (e := 6)
    (by decide) h hw ?_ (by decide) ?_ (by decide)
  · intro s hs hs6
    have hcases := hs.dvd_mul.mp (show s ∣ 2*3 from hs6)
    rcases hcases with h2 | h3
    · have := (Nat.prime_dvd_prime_iff_eq hs Nat.prime_two).mp h2
      subst s; decide
    · have := (Nat.prime_dvd_prime_iff_eq hs (by decide : Nat.Prime 3)).mp h3
      subst s; decide
  · apply Nat.prime_def_le_sqrt.mpr
    refine ⟨by decide, fun s hs hsqrt => ?_⟩
    have hbound : Nat.sqrt 207532837 < 14407 := Nat.sqrt_lt.mpr (by decide)
    exact noDivisor_spec (d := 14) (a := 2) (by decide +kernel) hs (by omega)

end Carmichael

#print axioms Carmichael.LeastCounterexample.squarefree_predecessor_exchange
#print axioms Carmichael.LeastCounterexample.exact_seven_ninth_power
