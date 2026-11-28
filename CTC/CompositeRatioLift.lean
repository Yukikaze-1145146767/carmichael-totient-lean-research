import CTC.Basic

namespace Carmichael

/-- 互素条件下，用复合整数的平方联合提升 totient。 -/
theorem composite_square_lift_of_totient_ratio {P b d : ℕ}
    (hPd : P.Coprime d) (hratio : b.totient = P.totient * d.totient) :
    (P ^ 2 * d).totient = P * b.totient := by
  have hsquare : (P ^ 2).totient = P * P.totient := by
    rw [pow_two]
    exact totient_mul_of_prime_support (fun _ _ h => h)
  rw [Nat.totient_mul (hPd.pow_left 2), hsquare, mul_assoc, ← hratio]

/-- 在同一较小目标值上联合恢复多个被除去的素因子。 -/
theorem hasMate_mul_of_coprime_divisor_ratio {P a b d : ℕ}
    (hP : 1 < P) (hsqa : P ^ 2 ∣ a)
    (hd : 0 < d) (hdb : d ∣ b) (hPb : P.Coprime b)
    (hphi : b.totient = a.totient)
    (hratio : b.totient = P.totient * d.totient) : HasMate (P * a) := by
  have hPpos : 0 < P := by omega
  have hPa : P ∣ a := dvd_trans (by exact ⟨P, by ring⟩ : P ∣ P ^ 2) hsqa
  have hPd : P.Coprime d := Nat.Coprime.of_dvd_right hdb hPb
  refine ⟨P ^ 2 * d, Nat.mul_pos (pow_pos hPpos 2) hd, ?_, ?_⟩
  · intro heq
    obtain ⟨u, hu⟩ := hsqa
    have hdu : d = P * u := by
      apply Nat.eq_of_mul_eq_mul_left (pow_pos hPpos 2)
      calc
        P ^ 2 * d = P * a := heq
        _ = P ^ 2 * (P * u) := by rw [hu]; ring
    have hPone : P = 1 := hPd.eq_one_of_dvd ⟨u, hdu⟩
    omega
  · rw [composite_square_lift_of_totient_ratio hPd hratio, hphi]
    exact (totient_mul_of_prime_support (fun _ _ h => dvd_trans h hPa)).symm

/-- 假想反例排除同一较小原像上的复合提升比值。 -/
theorem Counterexample.coprime_fiber_no_composite_ratio {P a b d : ℕ}
    (hn : Counterexample (P * a)) (hP : 1 < P) (hsqa : P ^ 2 ∣ a)
    (hd : 0 < d) (hdb : d ∣ b) (hPb : P.Coprime b)
    (hphi : b.totient = a.totient) :
    b.totient ≠ P.totient * d.totient := by
  intro hratio
  exact hn.2 (hasMate_mul_of_coprime_divisor_ratio hP hsqa hd hdb hPb hphi hratio)

/-- 先恢复原像中仍保留的素因子，再联合处理缺失的部分。 -/
theorem hasMate_mul_of_retained_factor {U V a b d : ℕ}
    (hV : 1 < V) (hsqa : V ^ 2 ∣ a) (hUa : U ∣ a)
    (hUb : ∀ q : ℕ, q.Prime → q ∣ U → q ∣ b)
    (hVU : V.Coprime U) (hVb : V.Coprime b)
    (hd : 0 < d) (hdb : d ∣ U * b)
    (hphi : b.totient = a.totient)
    (hratio : (U * b).totient = V.totient * d.totient) :
    HasMate (V * (U * a)) := by
  have hphi' : (U * b).totient = (U * a).totient := by
    rw [totient_mul_of_prime_support hUb,
      totient_mul_of_prime_support (fun _ _ h => dvd_trans h hUa), hphi]
  exact hasMate_mul_of_coprime_divisor_ratio hV
    (dvd_mul_of_dvd_right hsqa U) hd hdb (hVU.mul_right hVb) hphi' hratio

/-- 同一原像不满足三和七的单独比值，却满足联合比值。 -/
theorem joint_ratio_no_single_at_559 :
    ∀ d ∈ (559 : ℕ).divisors,
      (559 : ℕ).totient ≠ 2 * d.totient ∧
      (559 : ℕ).totient ≠ 6 * d.totient := by
  decide +kernel

/-- 以 P=21、b=559、d=43 构造原目标值的不同原像。 -/
theorem joint_composite_ratio_example : HasMate 37044 := by
  have ha : (1764 : ℕ).totient = 504 := by
    have hs : (1764 : ℕ).primeFactors = {2, 3, 7} := by decide +kernel
    have h := Nat.totient_eq_div_primeFactors_mul 1764
    norm_num [hs] at h
    exact h
  have hb : (559 : ℕ).totient = 504 := by
    have hs : (559 : ℕ).primeFactors = {13, 43} := by decide +kernel
    have h := Nat.totient_eq_div_primeFactors_mul 559
    norm_num [hs] at h
    exact h
  have h21 : (21 : ℕ).totient = 12 := by decide +kernel
  change HasMate (21 * 1764)
  apply hasMate_mul_of_coprime_divisor_ratio (b := 559) (d := 43)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [hb, ha]
  · rw [hb, h21, Nat.totient_prime (by decide : Nat.Prime 43)]

end Carmichael

#print axioms Carmichael.composite_square_lift_of_totient_ratio
#print axioms Carmichael.hasMate_mul_of_coprime_divisor_ratio
#print axioms Carmichael.Counterexample.coprime_fiber_no_composite_ratio
#print axioms Carmichael.hasMate_mul_of_retained_factor
#print axioms Carmichael.joint_ratio_no_single_at_559
#print axioms Carmichael.joint_composite_ratio_example
