import CTC.PredecessorLift

namespace Carmichael

/-- 用约数的 totient 比值实现删因子后的提升。 -/
theorem prime_square_lift_of_totient_ratio {p b d : ℕ}
    (hp : p.Prime) (hpd : ¬ p ∣ d)
    (hratio : b.totient = (p - 1) * d.totient) :
    (p ^ 2 * d).totient = p * b.totient := by
  calc
    (p ^ 2 * d).totient = (p * (p * d)).totient := by congr 1; ring
    _ = p * (p * d).totient :=
      Nat.totient_mul_of_prime_of_dvd hp (dvd_mul_right p d)
    _ = p * ((p - 1) * d.totient) := by
      rw [Nat.totient_mul_of_prime_of_not_dvd hp hpd]
    _ = p * b.totient := by rw [hratio]

/-- 素数立方分支中，满足约数比值条件的原像给出原目标值的另一原像。 -/
theorem hasMate_prime_mul_of_divisor_ratio {p a b d : ℕ}
    (hp : p.Prime) (hsqa : p ^ 2 ∣ a)
    (hd : 0 < d) (hdb : d ∣ b) (hpb : ¬ p ∣ b)
    (hphi : b.totient = a.totient)
    (hratio : b.totient = (p - 1) * d.totient) : HasMate (p * a) := by
  have hpa : p ∣ a := dvd_trans (by exact ⟨p, by ring⟩ : p ∣ p ^ 2) hsqa
  have hpd : ¬ p ∣ d := fun h => hpb (dvd_trans h hdb)
  refine ⟨p ^ 2 * d, Nat.mul_pos (pow_pos hp.pos 2) hd, ?_, ?_⟩
  · intro heq
    obtain ⟨u, hu⟩ := hsqa
    have hdu : d = p * u := by
      apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2)
      calc
        p ^ 2 * d = p * a := heq
        _ = p ^ 2 * (p * u) := by rw [hu]; ring
    exact hpd ⟨u, hdu⟩
  · rw [prime_square_lift_of_totient_ratio hp hpd hratio, hphi,
      Nat.totient_mul_of_prime_of_dvd hp hpa]

/-- 假想反例排除较小原像中全部可用的约数比值。 -/
theorem Counterexample.factor_fiber_no_divisor_ratio {p a b : ℕ}
    (hn : Counterexample (p * a)) (hp : p.Prime) (hsqa : p ^ 2 ∣ a)
    (hb : 0 < b) (hne : b ≠ a) (hphi : b.totient = a.totient)
    {d : ℕ} (hd : 0 < d) (hdb : d ∣ b) :
    b.totient ≠ (p - 1) * d.totient := by
  have hpa : p ∣ a := dvd_trans (by exact ⟨p, by ring⟩ : p ∣ p ^ 2) hsqa
  have hpb := hn.factor_fiber_avoids_prime hp hpa hb hne hphi
  intro hratio
  exact hn.2 (hasMate_prime_mul_of_divisor_ratio hp hsqa hd hdb hpb hphi hratio)

/-- 互素分解允许一次删去整个复合因子。 -/
theorem Counterexample.factor_fiber_no_unitary_block {p a b c d : ℕ}
    (hn : Counterexample (p * a)) (hp : p.Prime) (hsqa : p ^ 2 ∣ a)
    (hb : 0 < b) (hne : b ≠ a) (hphi : b.totient = a.totient)
    (hbc : b = c * d) (hcop : c.Coprime d) : c.totient ≠ p - 1 := by
  intro hcphi
  have hd : 0 < d := Nat.pos_of_mul_pos_left (by rw [← hbc]; exact hb)
  have hdb : d ∣ b := by rw [hbc]; exact dvd_mul_left d c
  apply hn.factor_fiber_no_divisor_ratio hp hsqa hb hne hphi hd hdb
  rw [hbc, Nat.totient_mul hcop, hcphi]

/-- 七的立方分支排除较小原像中恰好出现二次的素因子三。 -/
theorem Counterexample.seven_factor_fiber_no_unitary_nine {a b d : ℕ}
    (hn : Counterexample (7 * a)) (hsqa : 49 ∣ a)
    (hb : 0 < b) (hne : b ≠ a) (hphi : b.totient = a.totient)
    (hbc : b = 9 * d) : ¬ Nat.Coprime 9 d := by
  intro hcop
  have h := hn.factor_fiber_no_unitary_block (by decide : Nat.Prime 7)
    (by simpa using hsqa) hb hne hphi hbc hcop
  exact h (by decide +kernel)

end Carmichael

#print axioms Carmichael.prime_square_lift_of_totient_ratio
#print axioms Carmichael.hasMate_prime_mul_of_divisor_ratio
#print axioms Carmichael.Counterexample.factor_fiber_no_divisor_ratio
#print axioms Carmichael.Counterexample.factor_fiber_no_unitary_block
#print axioms Carmichael.Counterexample.seven_factor_fiber_no_unitary_nine
