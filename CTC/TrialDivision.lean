import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt

namespace Carmichael

/-- 核验从奇数 a 开始的连续 2^k 个奇数候选除数。 -/
def trialInterval (n : ℕ) : ℕ → ℕ → Bool
  | 0, a => n % a != 0
  | k+1, a => trialInterval n k a && trialInterval n k (a+2^(k+1))

private theorem trialInterval_sound {n : ℕ} (k a : ℕ)
    (h : trialInterval n k a = true) {i : ℕ} (lo : a ≤ i)
    (hi : i < a+2^(k+1)) (hodd : i % 2 = 1) (ha : a % 2 = 1) : ¬ i ∣ n := by
  induction k generalizing a i with
  | zero =>
    change i < a + 2 at hi
    have he : i = a := by omega
    subst i
    simpa [trialInterval, Nat.dvd_iff_mod_eq_zero] using h
  | succ k ih =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
    by_cases hm : i < a+2^(k+1)
    · exact ih a hl lo hm hodd ha
    · apply ih (a+2^(k+1)) hr (by omega)
      · rw [pow_succ] at hi
        omega
      · exact hodd
      · have hpow : 2^(k+1) % 2 = 0 := by
          apply Nat.dvd_iff_mod_eq_zero.mp
          exact dvd_pow_self 2 (Nat.succ_ne_zero k)
        simp [Nat.add_mod, hpow, ha]

theorem prime_of_trialInterval {n k : ℕ} (hn : 2 ≤ n)
    (hodd : n % 2 = 1) (bound : n < (3+2^(k+1))*(3+2^(k+1)))
    (h : trialInterval n k 3 = true) : n.Prime := by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨hn, fun i hi hib => ?_⟩
  by_cases heven : i % 2 = 0
  · intro hdiv
    have h2i : 2 ∣ i := Nat.dvd_iff_mod_eq_zero.mpr heven
    have h2n : 2 ∣ n := dvd_trans h2i hdiv
    have hnmod : n % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp h2n
    omega
  · have hi3 : 3 ≤ i := by omega
    have hiodd : i % 2 = 1 := by
      have himod : i % 2 < 2 := Nat.mod_lt i (by decide)
      omega
    exact trialInterval_sound k 3 h (by omega)
      (lt_of_le_of_lt hib (Nat.sqrt_lt.mpr bound)) hiodd (by decide)

end Carmichael
