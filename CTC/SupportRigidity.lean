import CTC.Basic

/-! Support rigidity for a squarefull positive integer. This is a conditional
uniqueness theorem, not a proof of Carmichael's conjecture or a novelty claim. -/

namespace Carmichael

private theorem prime_not_dvd_prod {p : ℕ} (hp : p.Prime)
    (s : Finset ℕ) (h : ∀ q ∈ s, ¬ p ∣ q) : ¬ p ∣ ∏ q ∈ s, q := by
  induction s using Finset.induction_on with
  | empty => simpa using hp.not_dvd_one
  | @insert q s hq ih =>
    rw [Finset.prod_insert hq]
    exact hp.not_dvd_mul (h q (Finset.mem_insert_self q s))
      (ih fun r hr => h r (Finset.mem_insert_of_mem hr))

/-- If every prime divisor of `n` occurs at least twice, a positive integer
with no new prime divisors and the same totient must equal `n`. -/
theorem eq_of_totient_eq_of_squarefull_support {n k : ℕ}
    (hn : 0 < n) (hk : 0 < k)
    (hsq : ∀ p : ℕ, p.Prime → p ∣ n → p ^ 2 ∣ n)
    (hs : ∀ p : ℕ, p.Prime → p ∣ k → p ∣ n)
    (hφ : k.totient = n.totient) : k = n := by
  classical
  have hsub : k.primeFactors ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨hpp, hpk, _⟩ := Nat.mem_primeFactors.mp hp
    exact hpp.mem_primeFactors (hs p hpp hpk) (by omega)
  let s := n.primeFactors \ k.primeFactors
  let r := ∏ p ∈ s, p
  let d := ∏ p ∈ s, (p - 1)
  let rk := ∏ p ∈ k.primeFactors, p
  let dk := ∏ p ∈ k.primeFactors, (p - 1)
  have hdk : 0 < dk := by
    apply Finset.prod_pos
    intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  have hr : r * rk = ∏ p ∈ n.primeFactors, p := Finset.prod_sdiff hsub
  have hd : d * dk = ∏ p ∈ n.primeFactors, (p - 1) := Finset.prod_sdiff hsub
  have hek : n.totient * rk = k * dk := by
    simpa only [hφ] using Nat.totient_mul_prod_primeFactors k
  have hen : n.totient * (r * rk) = n * (d * dk) := by
    rw [hr, hd]
    exact Nat.totient_mul_prod_primeFactors n
  have heq : k * r = n * d := by
    apply Nat.eq_of_mul_eq_mul_left hdk
    calc
      dk * (k * r) = (k * dk) * r := by ring
      _ = (n.totient * rk) * r := by rw [hek]
      _ = n.totient * (r * rk) := by ring
      _ = n * (d * dk) := hen
      _ = dk * (n * d) := by ring
  have hempty : s = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    have hpn := (Finset.mem_sdiff.mp hp).1
    have hpk := (Finset.mem_sdiff.mp hp).2
    have hprime := Nat.prime_of_mem_primeFactors hpn
    have hnotk : ¬ p ∣ k := by
      intro h
      exact hpk (hprime.mem_primeFactors h (by omega))
    have hrest : ¬ p ∣ ∏ q ∈ s.erase p, q := by
      apply prime_not_dvd_prod hprime
      intro q hq hdvd
      have hqprime := Nat.prime_of_mem_primeFactors
        (Finset.mem_sdiff.mp (Finset.mem_erase.mp hq).2).1
      have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hprime hqprime).mp hdvd
      exact (Finset.mem_erase.mp hq).1 hpq.symm
    obtain ⟨t, ht⟩ := hsq p hprime (Nat.dvd_of_mem_primeFactors hpn)
    have herase : p * (∏ q ∈ s.erase p, q) = r :=
      Finset.mul_prod_erase s (fun q => q) hp
    have hcancel : k * (∏ q ∈ s.erase p, q) = p * (t * d) := by
      apply Nat.eq_of_mul_eq_mul_left hprime.pos
      calc
        p * (k * (∏ q ∈ s.erase p, q)) = k * r := by rw [← herase]; ring
        _ = n * d := heq
        _ = p * (p * (t * d)) := by rw [ht]; ring
    exact hprime.not_dvd_mul hnotk hrest ⟨t * d, hcancel⟩
  have hr1 : r = 1 := by simp [r, hempty]
  have hd1 : d = 1 := by simp [d, hempty]
  simpa [hr1, hd1] using heq

end Carmichael

#print axioms Carmichael.eq_of_totient_eq_of_squarefull_support
