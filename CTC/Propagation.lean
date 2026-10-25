import CTC.Basic

/-!
Necessary conditions for a counterexample, following the division-free argument
provided for Ford, The distribution of totients, Lemma 7.2, p. 38:
https://www.ford126.web.illinois.edu/wwwpapers/totients.pdf
These statements do not prove Carmichael's conjecture.
-/

namespace Carmichael

def PrimeSupportLE (a b : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → q ∣ a → q ∣ b

theorem Counterexample.prime_sq_dvd {n p : ℕ} (hn : Counterexample n)
    (hp : p.Prime) (hpn : p ∣ n) (hs : PrimeSupportLE (p - 1) n) :
    p ^ 2 ∣ n := by
  have hp2 := hp.two_le
  by_contra hsq
  obtain ⟨s, hns⟩ := hpn
  have hspos : 0 < s := by
    by_contra hz
    have : s = 0 := by omega
    simp [this] at hns
    have := hn.1
    omega
  have hps : ¬ p ∣ s := by
    rintro ⟨u, hu⟩
    apply hsq
    refine ⟨u, ?_⟩
    rw [hns, hu]
    ring
  have hsupport : PrimeSupportLE (p - 1) s := by
    intro q hq hqpred
    have hqn := hs q hq hqpred
    rw [hns] at hqn
    rcases hq.dvd_mul.mp hqn with hqp | hqs
    · have hqp_eq : q = p := (Nat.dvd_prime hp).mp hqp |>.resolve_left hq.ne_one
      subst q
      have hle := Nat.le_of_dvd (by omega : 0 < p - 1) hqpred
      omega
    · exact hqs
  have hphi : ((p - 1) * s).totient = n.totient := by
    rw [totient_mul_of_prime_support hsupport, hns,
      Nat.totient_mul_of_prime_of_not_dvd hp hps]
  have hcpos : 0 < (p - 1) * s := Nat.mul_pos (by omega) hspos
  have heq := hn.unique hcpos hphi
  rw [hns] at heq
  have := Nat.eq_of_mul_eq_mul_right hspos heq
  omega

theorem Counterexample.generated_prime_dvd {n d e t p : ℕ}
    (hn : Counterexample n) (hnde : n = d * (e * t))
    (hcop : d.Coprime (e * t)) (hs : PrimeSupportLE e t)
    (hpe : p = 1 + e * d.totient) (hp : p.Prime) : p ∣ n := by
  by_contra hpn
  have ht : 0 < t := by
    by_contra hz
    have : t = 0 := by omega
    simp [this] at hnde
    have := hn.1
    omega
  have hpt : ¬ p ∣ t := by
    intro h
    apply hpn
    rw [hnde]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h e) d
  have hpminus : p - 1 = e * d.totient := by omega
  have hphi : (p * t).totient = n.totient := by
    rw [Nat.totient_mul_of_prime_of_not_dvd hp hpt, hpminus,
      hnde, Nat.totient_mul hcop, totient_mul_of_prime_support hs]
    ring
  have heq := hn.unique (Nat.mul_pos hp.pos ht) hphi
  apply hpn
  rw [← heq]
  exact dvd_mul_right p t

theorem Counterexample.generated_prime_sq_dvd {n d e t p : ℕ}
    (hn : Counterexample n) (hnde : n = d * (e * t))
    (hcop : d.Coprime (e * t)) (hs : PrimeSupportLE e t)
    (hpe : p = 1 + e * d.totient) (hp : p.Prime)
    (hphiSupport : PrimeSupportLE d.totient n) : p ^ 2 ∣ n := by
  apply hn.prime_sq_dvd hp (hn.generated_prime_dvd hnde hcop hs hpe hp)
  intro q hq hqpred
  have hpminus : p - 1 = e * d.totient := by omega
  rw [hpminus] at hqpred
  rcases hq.dvd_mul.mp hqpred with hqe | hqphi
  · rw [hnde]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (hs q hq hqe) e) d
  · exact hphiSupport q hq hqphi

end Carmichael

#print axioms Carmichael.Counterexample.prime_sq_dvd
#print axioms Carmichael.Counterexample.generated_prime_dvd
#print axioms Carmichael.Counterexample.generated_prime_sq_dvd
