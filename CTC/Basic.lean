import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Linarith

/-! Positive-domain statements. No conjecture is introduced as an axiom. -/
namespace Carmichael

def HasMate (n : ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ k ≠ n ∧ k.totient = n.totient

def Counterexample (n : ℕ) : Prop := 0 < n ∧ ¬ HasMate n

def Conjecture : Prop := ∀ n : ℕ, 0 < n → HasMate n

theorem conjecture_iff_no_counterexample :
    Conjecture ↔ ¬ ∃ n, Counterexample n := by
  simp only [Conjecture, Counterexample, not_exists, not_and, not_not]

theorem Counterexample.unique {n : ℕ} (hn : Counterexample n)
    {k : ℕ} (hk : 0 < k) (hφ : k.totient = n.totient) : k = n := by
  by_contra hne
  exact hn.2 ⟨k, hk, hne, hφ⟩

theorem hasMate_of_odd {n : ℕ} (hn : 0 < n) (ho : Odd n) : HasMate n := by
  refine ⟨2 * n, by omega, by omega, Nat.totient_two_mul_of_odd ho⟩

theorem hasMate_two_mul_odd {n : ℕ} (hn : 0 < n) (ho : Odd n) :
    HasMate (2 * n) := by
  exact ⟨n, hn, by omega, (Nat.totient_two_mul_of_odd ho).symm⟩

theorem hasMate_of_not_four_dvd {n : ℕ} (hn : 0 < n) (h4 : ¬ 4 ∣ n) :
    HasMate n := by
  by_cases h2 : 2 ∣ n
  · obtain ⟨k, rfl⟩ := h2
    have hk : 0 < k := by omega
    have ho : Odd k := by
      rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
      rintro ⟨t, ht⟩
      apply h4
      exact ⟨t, by omega⟩
    exact hasMate_two_mul_odd hk ho
  · apply hasMate_of_odd hn
    rwa [← Nat.not_even_iff_odd, even_iff_two_dvd]

theorem Counterexample.four_dvd {n : ℕ} (hn : Counterexample n) : 4 ∣ n := by
  by_contra h4
  exact hn.2 (hasMate_of_not_four_dvd hn.1 h4)

/-- Scaling by an integer whose prime divisors are already present in `n`. -/
theorem totient_mul_of_prime_support {a n : ℕ}
    (hs : ∀ p : ℕ, p.Prime → p ∣ a → p ∣ n) :
    (a * n).totient = a * n.totient := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases ha0 : a = 0
    · simp [ha0]
    by_cases ha1 : a = 1
    · simp [ha1]
    obtain ⟨p, hp, hpa⟩ := Nat.exists_prime_and_dvd ha1
    obtain ⟨b, hab⟩ := hpa
    have hb0 : 0 < b := by
      by_contra hb
      have hbz : b = 0 := by omega
      simp [hbz] at hab
      exact ha0 hab
    have hba : b < a := by nlinarith [hp.two_le]
    have hbn : (b * n).totient = b * n.totient :=
      ih b hba (fun q hq hqb => hs q hq (dvd_trans hqb ⟨p, hab.trans (Nat.mul_comm p b)⟩))
    have hpn : p ∣ n := hs p hp ⟨b, hab⟩
    rw [hab, mul_assoc, Nat.totient_mul_of_prime_of_dvd hp
      (dvd_mul_of_dvd_right hpn b), hbn, mul_assoc]

end Carmichael

#print axioms Carmichael.conjecture_iff_no_counterexample
#print axioms Carmichael.Counterexample.unique
#print axioms Carmichael.hasMate_of_not_four_dvd
#print axioms Carmichael.Counterexample.four_dvd
#print axioms Carmichael.totient_mul_of_prime_support
