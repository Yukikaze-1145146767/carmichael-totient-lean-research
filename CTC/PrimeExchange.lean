import CTC.Propagation

namespace Carmichael

/-! A prime replacement allowing exponent redistribution, not a proof of CTC.
The case `f = 1` recovers the earlier deletion-only construction.
No claim of novelty is made. -/

theorem hasMate_of_prime_exchange {d e f t p : ℕ}
    (ht : 0 < t) (hf : 0 < f) (hcop : d.Coprime (e * t))
    (hse : PrimeSupportLE e t) (hsf : PrimeSupportLE f t)
    (hp : p.Prime) (hbalance : (p - 1) * f = e * d.totient)
    (hpn : ¬ p ∣ d * (e * t)) : HasMate (d * (e * t)) := by
  have hpt : ¬ p ∣ t := by
    intro h
    exact hpn (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h e) d)
  have hpft : ¬ p ∣ f * t := by
    intro h
    rcases hp.dvd_mul.mp h with hpf | hpt'
    · exact hpt (hsf p hp hpf)
    · exact hpt hpt'
  refine ⟨p * (f * t), Nat.mul_pos hp.pos (Nat.mul_pos hf ht), ?_, ?_⟩
  · intro heq
    apply hpn
    rw [← heq]
    exact dvd_mul_right p (f * t)
  · rw [Nat.totient_mul_of_prime_of_not_dvd hp hpft,
      totient_mul_of_prime_support hsf, Nat.totient_mul hcop,
      totient_mul_of_prime_support hse]
    calc
      (p - 1) * (f * t.totient) = ((p - 1) * f) * t.totient := by ring
      _ = (e * d.totient) * t.totient := by rw [hbalance]
      _ = d.totient * (e * t.totient) := by ring

theorem Counterexample.exchanged_prime_dvd {n d e f t p : ℕ}
    (hn : Counterexample n) (hnde : n = d * (e * t))
    (hf : 0 < f) (hcop : d.Coprime (e * t))
    (hse : PrimeSupportLE e t) (hsf : PrimeSupportLE f t)
    (hp : p.Prime) (hbalance : (p - 1) * f = e * d.totient) : p ∣ n := by
  by_contra hpn
  have hpos : 0 < d * (e * t) := by rw [← hnde]; exact hn.1
  have ht : 0 < t := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left hpos)
  have hpn' : ¬ p ∣ d * (e * t) := by rwa [← hnde]
  apply hn.2
  rw [hnde]
  exact hasMate_of_prime_exchange ht hf hcop hse hsf hp hbalance hpn'

/-- `1764 = 49 * (2 * 18)` is replaced by `29 * (3 * 18) = 1566`.
The exponent of 3 increases, which a deletion-only replacement cannot do. -/
theorem example_prime_exchange : HasMate 1764 := by
  have hphi : (49 : ℕ).totient = 42 := by
    have h := Nat.totient_prime_pow (by decide : Nat.Prime 7)
      (by norm_num : 0 < (2 : ℕ))
    norm_num at h
    exact h
  apply hasMate_of_prime_exchange (d := 49) (e := 2) (f := 3) (t := 18) (p := 29)
  · norm_num
  · norm_num
  · decide
  · intro q _ hq
    exact dvd_trans hq (by norm_num : 2 ∣ 18)
  · intro q _ hq
    exact dvd_trans hq (by norm_num : 3 ∣ 18)
  · decide
  · norm_num [hphi]
  · norm_num

end Carmichael

#print axioms Carmichael.hasMate_of_prime_exchange
#print axioms Carmichael.Counterexample.exchanged_prime_dvd
#print axioms Carmichael.example_prime_exchange
