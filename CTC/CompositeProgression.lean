import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Totient

namespace Carmichael

private theorem power_period {r m : ℕ} (hm : 0 < m) (h : r.Coprime m) :
    ∃ D : ℕ, 0 < D ∧ Nat.ModEq m (r^D) 1 := by
  let _ : NeZero m := ⟨hm.ne'⟩
  let u := ZMod.unitOfCoprime r h
  refine ⟨orderOf u, orderOf_pos u, (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  have hu := congrArg (fun z : (ZMod m)ˣ => (z : ZMod m)) (pow_orderOf_eq_one u)
  simpa only [Nat.cast_pow, Nat.cast_one, Units.val_pow_eq_pow_val,
    Units.val_one, u, ZMod.coe_unitOfCoprime] using hu

/-- Starting at any positive exponent, every finite family of positive
coefficients has a common subprogression of composite values. -/
theorem finite_coefficients_composite_progression (C : Finset ℕ) {r k b : ℕ}
    (hr : 1 < r) (hk : 0 < k) (hb : 0 < b) (hC : ∀ c ∈ C, 0 < c) :
    ∃ D : ℕ, 0 < D ∧ b ∣ D ∧ ∀ t : ℕ, 0 < t → ∀ c ∈ C,
      ¬ Nat.Prime (1+c*r^(k+D*t)) := by
  classical
  have hperiod (c : ℕ) : ∃ L : ℕ, 0 < L ∧ Nat.ModEq (1+c*r^k) (r^L) 1 := by
    apply power_period (m := 1+c*r^k) (by omega)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [pow_succ, ← mul_assoc, Nat.coprime_add_mul_right_right]
    simp
  choose L hpos hmod using hperiod
  let D := b * ∏ c ∈ C, L c
  have hD : 0 < D := Nat.mul_pos hb (Finset.prod_pos fun c _ => hpos c)
  refine ⟨D, hD, dvd_mul_right _ _, ?_⟩
  intro t ht c hc hprime
  have hLD : L c ∣ D*t := dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem L hc) b) t
  obtain ⟨j, hj⟩ := hLD
  have hm : Nat.ModEq (1+c*r^k) (r^(D*t)) 1 := by
    rw [hj, pow_mul]
    simpa using (hmod c).pow j
  have hdvd : 1+c*r^k ∣ 1+c*r^(k+D*t) := by
    apply Nat.modEq_zero_iff_dvd.mp
    apply Nat.ModEq.trans _ (dvd_refl (1+c*r^k)).modEq_zero_nat
    simpa [pow_add, mul_assoc] using ((hm.mul_left (c*r^k)).add_left 1)
  have hcpos := hC c hc
  have hlt : 1+c*r^k < 1+c*r^(k+D*t) := by
    have h1 : k < k+D*t := Nat.lt_add_of_pos_right (Nat.mul_pos hD ht)
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hr h1) hcpos) 1
  have hstart : 1 < 1+c*r^k := by have := Nat.mul_pos hcpos (pow_pos (by omega : 0 < r) k); omega
  rcases (Nat.dvd_prime hprime).mp hdvd with h | h <;> omega

end Carmichael

#print axioms Carmichael.finite_coefficients_composite_progression
