import CTC.MinimalCounterexample
import CTC.PrimeExchange

namespace Carmichael

/-- 移去 r 的完整幂，将 (r-1)/2 转入原有素因子后，4*r^k+1 若为素数便必须出现。 -/
theorem LeastCounterexample.four_times_prime_power_sq_dvd {n r k w q : ℕ}
    (hn : LeastCounterexample n) (hr : r.Prime) (hr2 : r ≠ 2)
    (hform : n = r^(k+1)*w) (hrw : ¬ r ∣ w)
    (hq : q.Prime) (heq : q = 4*r^k+1) : q^2 ∣ n := by
  have h2r := (Nat.coprime_primes Nat.prime_two hr).mpr (Ne.symm hr2)
  have h4 := hn.1.four_dvd
  rw [hform] at h4
  have h4w := ((h2r.pow_left 2).pow_right (k+1)).dvd_of_dvd_mul_left h4
  obtain ⟨v, hv⟩ := h4w
  have hrn : r ∣ n := hform ▸ dvd_mul_of_dvd_left (dvd_pow_self r (by omega)) w
  have hrval := hr.eq_two_or_odd.resolve_left hr2
  obtain ⟨f, hf⟩ : 2 ∣ r-1 := by omega
  have hf0 : 0 < f := by have := hr.two_le; omega
  apply hn.prime_square_dvd hq
  apply hn.1.exchanged_prime_dvd (d := r^(k+1)) (e := 2) (f := f) (t := 2*v)
  · rw [hform, hv]; ring
  · exact hf0
  · rw [show 2*(2*v) = w by omega]
    exact (hr.coprime_iff_not_dvd.mpr hrw).pow_left _
  · exact fun s _ h => dvd_mul_of_dvd_left h v
  · intro s hs hsf
    have hpred : s ∣ r-1 := hf ▸ dvd_mul_of_dvd_right hsf 2
    have hsn := hn.predecessor_support hr hrn s hs hpred
    rw [hform] at hsn
    have hsw : s ∣ w := (hs.dvd_mul.mp hsn).resolve_left (by
      intro hsr
      have hh := (Nat.prime_dvd_prime_iff_eq hs hr).mp (hs.dvd_of_dvd_pow hsr)
      have hle := Nat.le_of_dvd (show 0 < r-1 by have := hr.two_le; omega) hpred
      omega)
    rw [hv, show 4*v = 2*(2*v) by ring] at hsw
    exact (hs.dvd_mul.mp hsw).elim (fun h => dvd_mul_of_dvd_left h v) id
  · exact hq
  · rw [heq, Nat.add_sub_cancel, Nat.totient_prime_pow_succ hr, hf]; ring

theorem LeastCounterexample.twentynine_sq_of_exact_seven_square {n w : ℕ}
    (hn : LeastCounterexample n) (h : n = 49*w) (hw : ¬ 7 ∣ w) : 29^2 ∣ n :=
  hn.four_times_prime_power_sq_dvd (r := 7) (k := 1) (by decide) (by decide)
    h hw (by decide) (by decide)

end Carmichael

#print axioms Carmichael.LeastCounterexample.four_times_prime_power_sq_dvd
#print axioms Carmichael.LeastCounterexample.twentynine_sq_of_exact_seven_square
