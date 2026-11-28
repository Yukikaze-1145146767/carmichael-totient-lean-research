import CTC.UniversalTotientMultiplier

namespace Carmichael

/-- A supported cofactor transfer forces a repeated prime in the divisor block. -/
theorem LeastCounterexample.cofactor_transfer
    {p s w r c t j d : ℕ}
    (hn : LeastCounterexample (p ^ (s + 1) * w)) (hp : p.Prime)
    (hpw : ¬ p ∣ w) (hc : 0 < c) (hpc : ¬ p ∣ c)
    (hw : w.totient = p ^ r * (p - 1) * c.totient)
    (htc : t ∣ c) (ht : t.totient = p ^ j * d) (hrj : 0 < r + j)
    (hpd : ¬ p ∣ d)
    (hm : SupportedTotientMultiplier ((p - 1) * d)) :
    ∃ q : ℕ, q.Prime ∧ q ∣ t ∧ q ^ 2 ∣ c ∧ q ^ 2 ∣ p ^ (s + 1) * w := by
  obtain ⟨u, rfl⟩ := htc
  have htu : 0 < t * u := by simpa using hc
  have hpu : ¬ p ∣ u := by
    intro h
    exact hpc (dvd_mul_of_dvd_right h t)
  by_cases hcop : t.Coprime u
  · have hpred : ¬ p ∣ p - 1 := by
      intro h
      have hp2 := hp.two_le
      have hle := Nat.le_of_dvd (show 0 < p - 1 by omega) h
      omega
    obtain ⟨k, hk, hks, hkφ⟩ := hm u (Nat.pos_of_mul_pos_left htu)
    have hpk : ¬ p ∣ k := by
      intro h
      exact (hp.not_dvd_mul hpred hpd) (hks p hp h)
    have hpku : ¬ p ∣ k * u := hp.not_dvd_mul hpk hpu
    have hphi :
        (p ^ (r + j + s + 1) * (k * u)).totient =
          (p ^ (s + 1) * w).totient := by
      rw [Nat.totient_mul ((hp.coprime_iff_not_dvd.mpr hpku).pow_left _),
        Nat.totient_prime_pow_succ hp, hkφ,
        Nat.totient_mul ((hp.coprime_iff_not_dvd.mpr hpw).pow_left _),
        Nat.totient_prime_pow_succ hp, hw, Nat.totient_mul hcop, ht,
        pow_add, pow_add]
      ring
    have heq := hn.1.unique
      (Nat.mul_pos (pow_pos hp.pos (r + j + s + 1))
        (Nat.mul_pos hk (Nat.pos_of_mul_pos_left htu))) hphi
    have hcancel : p ^ (r + j) * (k * u) = w := by
      apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos (s + 1))
      calc
        p ^ (s + 1) * (p ^ (r + j) * (k * u)) =
            (p ^ (s + 1) * p ^ (r + j)) * (k * u) := by ring
        _ = p ^ ((s + 1) + (r + j)) * (k * u) := by rw [← pow_add]
        _ = p ^ (r + j + s + 1) * (k * u) := by
          rw [show (s + 1) + (r + j) = r + j + s + 1 by omega]
        _ = p ^ (s + 1) * w := heq
    have hpw' : p ∣ w := by
      rw [← hcancel]
      exact dvd_mul_of_dvd_left (dvd_pow_self p hrj.ne') _
    exact (hpw hpw').elim
  · obtain ⟨q, hq, hqt, hqu⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
    have hsq : q ^ 2 ∣ t * u := by
      rw [pow_two]
      exact Nat.mul_dvd_mul hqt hqu
    have hqφ : q ∣ (t * u).totient := by
      apply dvd_trans _ (Nat.totient_dvd_of_dvd hsq)
      rw [Nat.totient_prime_pow_succ hq 1, pow_one]
      exact dvd_mul_right _ _
    refine ⟨q, hq, hqt, hsq, hn.prime_square_dvd_of_dvd_totient hq ?_⟩
    apply dvd_trans _ (Nat.totient_dvd_of_dvd (dvd_mul_left w (p ^ (s + 1))))
    rw [hw]
    exact dvd_mul_of_dvd_right hqφ _

/-- The transfer conclusion when the divisor block is itself prime. -/
theorem LeastCounterexample.cofactor_transfer_prime
    {p s w r c q j d : ℕ}
    (hn : LeastCounterexample (p ^ (s + 1) * w)) (hp : p.Prime)
    (hpw : ¬ p ∣ w) (hc : 0 < c) (hpc : ¬ p ∣ c)
    (hw : w.totient = p ^ r * (p - 1) * c.totient)
    (hq : q.Prime) (hqc : q ∣ c) (ht : q.totient = p ^ j * d)
    (hrj : 0 < r + j) (hpd : ¬ p ∣ d)
    (hm : SupportedTotientMultiplier ((p - 1) * d)) :
    q ^ 2 ∣ c ∧ q ^ 2 ∣ p ^ (s + 1) * w := by
  obtain ⟨q', hq', hq't, hq'c, hq'n⟩ :=
    hn.cofactor_transfer hp hpw hc hpc hw hqc ht hrj hpd hm
  have hqeq : q' = q :=
    ((Nat.dvd_prime hq).mp hq't).resolve_left hq'.ne_one
  subst q'
  exact ⟨hq'c, hq'n⟩

end Carmichael

#print axioms Carmichael.LeastCounterexample.cofactor_transfer
#print axioms Carmichael.LeastCounterexample.cofactor_transfer_prime
