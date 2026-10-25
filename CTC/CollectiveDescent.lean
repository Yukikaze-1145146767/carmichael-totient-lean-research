import CTC.Basic

namespace Carmichael

/-! A short collective descent step for a coprime multiplier. -/

theorem hasMate_mul_of_coprime_of_prime_pred_not_dvd
    {d a : ℕ} (hd : 0 < d) (hda : Nat.Coprime d a)
    (hpred : ∀ p : ℕ, p.Prime → p ∣ d → ¬ p - 1 ∣ a.totient)
    (ha : HasMate a) : HasMate (d * a) := by
  obtain ⟨b, hbpos, hbne, hbphi⟩ := ha
  have hdb : Nat.Coprime d b := by
    apply Nat.coprime_of_dvd
    intro p hp hpd hpb
    apply hpred p hp hpd
    simpa [Nat.totient_prime hp, hbphi] using Nat.totient_dvd_of_dvd hpb
  refine ⟨d * b, Nat.mul_pos hd hbpos, ?_, ?_⟩
  · intro heq
    exact hbne (Nat.eq_of_mul_eq_mul_left hd heq)
  · calc
      (d * b).totient = d.totient * b.totient := Nat.totient_mul hdb
      _ = d.totient * a.totient := by rw [hbphi]
      _ = (d * a).totient := (Nat.totient_mul hda).symm

theorem Counterexample.descend_mul_of_coprime_of_prime_pred_not_dvd
    {d a : ℕ} (hd : 0 < d) (hda : Nat.Coprime d a)
    (hpred : ∀ p : ℕ, p.Prime → p ∣ d → ¬ p - 1 ∣ a.totient)
    (hN : Counterexample (d * a)) : Counterexample a := by
  constructor
  · exact Nat.pos_of_mul_pos_left hN.1
  · intro ha
    exact hN.2 (hasMate_mul_of_coprime_of_prime_pred_not_dvd hd hda hpred ha)

end Carmichael

#print axioms Carmichael.hasMate_mul_of_coprime_of_prime_pred_not_dvd
#print axioms Carmichael.Counterexample.descend_mul_of_coprime_of_prime_pred_not_dvd
