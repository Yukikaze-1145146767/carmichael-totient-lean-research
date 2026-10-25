import CTC.Basic

namespace Carmichael

/-- 奇素数不在原数中时，任何整数乘子都不能使 totient 恰好放大该素数倍。 -/
theorem not_prime_totient_multiple {p b c : ℕ} (hb : 0 < b)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpb : ¬ p ∣ b) :
    (c * b).totient ≠ p * b.totient := by
  have hf : 0 < b.totient := Nat.totient_pos.mpr hb
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  induction c using Nat.strong_induction_on with
  | h c ih =>
    intro heq
    by_cases hc0 : c = 0
    · simp only [hc0, zero_mul, Nat.totient_zero] at heq
      have := Nat.mul_pos hp.pos hf
      omega
    by_cases hc1 : c = 1
    · simp only [hc1, one_mul] at heq
      nlinarith
    obtain ⟨q, hq, hqc⟩ := Nat.exists_prime_and_dvd hc1
    obtain ⟨d, hcd⟩ := hqc
    have hd : 0 < d := by
      by_contra h
      have hz : d = 0 := by omega
      exact hc0 (by rw [hcd, hz, mul_zero])
    have hdc : d < c := by rw [hcd]; have := hq.two_le; nlinarith
    have hdiv : b.totient ∣ (d * b).totient :=
      Nat.totient_dvd_of_dvd (dvd_mul_left b d)
    obtain ⟨t, ht⟩ := hdiv
    rw [hcd, mul_assoc] at heq
    by_cases hqd : q ∣ d * b
    · rw [Nat.totient_mul_of_prime_of_dvd hq hqd, ht] at heq
      have hqt : q * t = p := by
        apply Nat.eq_of_mul_eq_mul_left hf
        calc
          b.totient * (q * t) = q * (b.totient * t) := by ring
          _ = p * b.totient := heq
          _ = b.totient * p := by ring
      have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp ⟨t, hqt.symm⟩
      subst q
      have ht1 : t = 1 := by
        apply Nat.eq_of_mul_eq_mul_left hp.pos
        simpa using hqt
      have hpd : p ∣ d := (hp.dvd_mul.mp hqd).resolve_right hpb
      obtain ⟨u, hu⟩ := hpd
      have hpbb : p * b ∣ d * b := ⟨u, by rw [hu]; ring⟩
      have hpred := Nat.totient_dvd_of_dvd hpbb
      rw [Nat.totient_mul_of_prime_of_not_dvd hp hpb, ht, ht1, mul_one] at hpred
      have hle := Nat.le_of_dvd hf hpred
      have hpred2 : 2 ≤ p - 1 := by omega
      nlinarith
    · rw [Nat.totient_mul_of_prime_of_not_dvd hq hqd, ht] at heq
      have hqt : (q - 1) * t = p := by
        apply Nat.eq_of_mul_eq_mul_left hf
        calc
          b.totient * ((q - 1) * t) = (q - 1) * (b.totient * t) := by ring
          _ = p * b.totient := heq
          _ = b.totient * p := by ring
      rcases (Nat.dvd_prime hp).mp (show q - 1 ∣ p from ⟨t, hqt.symm⟩) with hpred | hpred
      · have htp : t = p := by simpa [hpred] using hqt
        apply ih d hdc
        rw [ht, htp, Nat.mul_comm]
      · have hpm : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
        have hqm := hq.eq_two_or_odd
        have := hq.two_le
        omega

theorem prime_dvd_of_totient_ratio_of_dvd {p b k : ℕ} (hb : 0 < b)
    (hp : p.Prime) (hp2 : p ≠ 2) (hbk : b ∣ k)
    (hphi : k.totient = p * b.totient) : p ∣ b := by
  by_contra hpb
  obtain ⟨c, rfl⟩ := hbk
  exact (not_prime_totient_multiple (c := c) hb hp hp2 hpb)
    (by simpa only [Nat.mul_comm] using hphi)

end Carmichael

#print axioms Carmichael.not_prime_totient_multiple
#print axioms Carmichael.prime_dvd_of_totient_ratio_of_dvd
