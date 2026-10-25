import CTC.Basic

namespace Carmichael

/-- A prime absent from the candidate list for `φ(a)` cannot destroy a mate
when multiplying the input by that prime. This is not a proof of CTC. -/
theorem hasMate_mul_prime_of_pred_not_dvd {a p : ℕ}
    (ha : HasMate a) (hp : p.Prime) (hpred : ¬ p - 1 ∣ a.totient) :
    HasMate (p * a) := by
  have hpa : ¬ p ∣ a := by
    intro hpa
    apply hpred
    simpa [Nat.totient_prime hp] using Nat.totient_dvd_of_dvd hpa
  obtain ⟨b, hbpos, hbne, hbphi⟩ := ha
  have hpb : ¬ p ∣ b := by
    intro hpb
    apply hpred
    have hd := Nat.totient_dvd_of_dvd hpb
    simpa [Nat.totient_prime hp, hbphi] using hd
  refine ⟨p * b, Nat.mul_pos hp.pos hbpos, ?_, ?_⟩
  · intro heq
    exact hbne (Nat.eq_of_mul_eq_mul_left hp.pos heq)
  · rw [Nat.totient_mul_of_prime_of_not_dvd hp hpb,
      Nat.totient_mul_of_prime_of_not_dvd hp hpa, hbphi]

/-- Removing such a prime from a counterexample gives a smaller candidate.
The divisibility hypothesis is essential; it is not silently discharged. -/
theorem Counterexample.descend_prime {a p : ℕ}
    (hn : Counterexample (p * a)) (hp : p.Prime)
    (hpred : ¬ p - 1 ∣ a.totient) : Counterexample a := by
  constructor
  · exact Nat.pos_of_mul_pos_left hn.1
  · intro ha
    exact hn.2 (hasMate_mul_prime_of_pred_not_dvd ha hp hpred)

/-- If the smaller input already has a mate, its multiplication by a prime
can be a counterexample only at a candidate prime for the smaller fibre. -/
theorem Counterexample.pred_dvd_of_smaller_hasMate {a p : ℕ}
    (hn : Counterexample (p * a)) (hp : p.Prime) (ha : HasMate a) :
    p - 1 ∣ a.totient := by
  by_contra hpred
  exact hn.2 (hasMate_mul_prime_of_pred_not_dvd ha hp hpred)

/-- In particular, a prime occurring just once in a least counterexample
must contribute a shifted-prime square dividing its totient.
The smaller-input mate is an explicit hypothesis, not a conjectural axiom. -/
theorem Counterexample.pred_sq_dvd_of_smaller_hasMate {a p : ℕ}
    (hn : Counterexample (p * a)) (hp : p.Prime) (hpa : ¬ p ∣ a)
    (ha : HasMate a) : (p - 1) ^ 2 ∣ (p * a).totient := by
  obtain ⟨b, hb⟩ := hn.pred_dvd_of_smaller_hasMate hp ha
  refine ⟨b, ?_⟩
  rw [Nat.totient_mul_of_prime_of_not_dvd hp hpa, hb, pow_two, mul_assoc]

end Carmichael

#print axioms Carmichael.hasMate_mul_prime_of_pred_not_dvd
#print axioms Carmichael.Counterexample.descend_prime
#print axioms Carmichael.Counterexample.pred_dvd_of_smaller_hasMate
#print axioms Carmichael.Counterexample.pred_sq_dvd_of_smaller_hasMate
