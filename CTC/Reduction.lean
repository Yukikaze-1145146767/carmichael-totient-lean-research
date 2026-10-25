import CTC.Basic

namespace Carmichael

theorem hasMate_two_mul_of_four_dvd {n : ℕ} (h4 : 4 ∣ n)
    (hmate : HasMate n) : HasMate (2 * n) := by
  obtain ⟨m, hm, hmn, hphi⟩ := hmate
  have hn2 : 2 ∣ n := dvd_trans (by norm_num) h4
  by_cases hm2 : 2 ∣ m
  · refine ⟨2 * m, by omega, by omega, ?_⟩
    rw [Nat.totient_mul_of_prime_of_dvd Nat.prime_two hm2,
      Nat.totient_mul_of_prime_of_dvd Nat.prime_two hn2, hphi]
  · have hmo : Odd m := by
      rwa [← Nat.not_even_iff_odd, even_iff_two_dvd]
    refine ⟨4 * m, by omega, ?_, ?_⟩
    · intro heq
      obtain ⟨k, hk⟩ := h4
      apply hm2
      exact ⟨k, by omega⟩
    · calc
        (4 * m).totient = (2 * (2 * m)).totient := by congr 1; omega
        _ = 2 * (2 * m).totient :=
          Nat.totient_mul_of_prime_of_dvd Nat.prime_two (dvd_mul_right 2 m)
        _ = 2 * m.totient := by rw [Nat.totient_two_mul_of_odd hmo]
        _ = (2 * n).totient := by
          rw [Nat.totient_mul_of_prime_of_dvd Nat.prime_two hn2, hphi]

theorem conjecture_iff_mod_eight_four :
    Conjecture ↔ (∀ n : ℕ, 0 < n → n % 8 = 4 → HasMate n) := by
  constructor
  · intro h n hn _
    exact h n hn
  · intro h n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases h4 : 4 ∣ n
      · by_cases h8 : 8 ∣ n
        · obtain ⟨k, rfl⟩ := h8
          have hk : 0 < 4 * k := by omega
          have hlt : 4 * k < 8 * k := by omega
          have hmate := hasMate_two_mul_of_four_dvd (dvd_mul_right 4 k) (ih (4 * k) hlt hk)
          convert hmate using 1; omega
        · apply h n hn
          have hmod4 := Nat.mod_eq_zero_of_dvd h4
          have hmod8 : n % 8 ≠ 0 := by
            intro hz
            exact h8 (Nat.dvd_of_mod_eq_zero hz)
          omega
      · exact hasMate_of_not_four_dvd hn h4

end Carmichael

#print axioms Carmichael.hasMate_two_mul_of_four_dvd
#print axioms Carmichael.conjecture_iff_mod_eight_four
