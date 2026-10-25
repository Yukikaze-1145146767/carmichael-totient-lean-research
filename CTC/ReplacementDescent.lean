import CTC.SupportParametrization
import CTC.MinimalCounterexample

namespace Carmichael

/-- 消去共同支持集后，保留被删素数与新增素数的乘积等式。 -/
theorem support_exchange_balance {n k : ℕ} (_hn : 0 < n) (_hk : 0 < k)
    (hphi : k.totient = n.totient) :
    k * supportRadical (n.primeFactors \ k.primeFactors) *
        supportPredecessorProduct (k.primeFactors \ n.primeFactors) =
      n * supportRadical (k.primeFactors \ n.primeFactors) *
        supportPredecessorProduct (n.primeFactors \ k.primeFactors) := by
  let c := n.primeFactors ∩ k.primeFactors
  let s := n.primeFactors \ k.primeFactors
  let t := k.primeFactors \ n.primeFactors
  have hcn : c ⊆ n.primeFactors := Finset.inter_subset_left
  have hck : c ⊆ k.primeFactors := Finset.inter_subset_right
  have hsn : n.primeFactors \ c = s := by ext p; simp [c, s]
  have htk : k.primeFactors \ c = t := by ext p; simp [c, t]
  have hrn : supportRadical s * supportRadical c = supportRadical n.primeFactors := by
    simpa only [supportRadical, hsn] using
      (Finset.prod_sdiff (f := fun p : ℕ => p) hcn)
  have hrk : supportRadical t * supportRadical c = supportRadical k.primeFactors := by
    simpa only [supportRadical, htk] using
      (Finset.prod_sdiff (f := fun p : ℕ => p) hck)
  have hdn : supportPredecessorProduct s * supportPredecessorProduct c =
      supportPredecessorProduct n.primeFactors := by
    simpa only [supportPredecessorProduct, hsn] using
      (Finset.prod_sdiff (f := fun p : ℕ => p - 1) hcn)
  have hdk : supportPredecessorProduct t * supportPredecessorProduct c =
      supportPredecessorProduct k.primeFactors := by
    simpa only [supportPredecessorProduct, htk] using
      (Finset.prod_sdiff (f := fun p : ℕ => p - 1) hck)
  have hcpos : 0 < supportPredecessorProduct c :=
    supportPredecessorProduct_pos fun _ hp => Nat.prime_of_mem_primeFactors (hcn hp)
  have hen : n.totient * (supportRadical s * supportRadical c) =
      n * (supportPredecessorProduct s * supportPredecessorProduct c) := by
    rw [hrn, hdn]
    exact Nat.totient_mul_prod_primeFactors n
  have hek : n.totient * (supportRadical t * supportRadical c) =
      k * (supportPredecessorProduct t * supportPredecessorProduct c) := by
    rw [hrk, hdk, ← hphi]
    exact Nat.totient_mul_prod_primeFactors k
  change k * supportRadical s * supportPredecessorProduct t =
    n * supportRadical t * supportPredecessorProduct s
  apply Nat.eq_of_mul_eq_mul_left hcpos
  calc
    supportPredecessorProduct c *
        (k * supportRadical s * supportPredecessorProduct t) =
        (k * (supportPredecessorProduct t * supportPredecessorProduct c)) *
          supportRadical s := by ring
    _ = (n.totient * (supportRadical t * supportRadical c)) * supportRadical s :=
      by rw [hek]
    _ = (n.totient * (supportRadical s * supportRadical c)) * supportRadical t :=
      by ring
    _ = (n * (supportPredecessorProduct s * supportPredecessorProduct c)) *
        supportRadical t := by rw [hen]
    _ = supportPredecessorProduct c *
        (n * supportRadical t * supportPredecessorProduct s) := by ring

/-- 删去至少出现两次的素数，必须由新增素数的减一项补足。 -/
theorem removed_prime_dvd_new_predecessors {n k p : ℕ}
    (hn : 0 < n) (hk : 0 < k) (hphi : k.totient = n.totient)
    (hp : p.Prime) (hsq : p ^ 2 ∣ n) (hpk : ¬ p ∣ k) :
    p ∣ supportPredecessorProduct (k.primeFactors \ n.primeFactors) := by
  let s := n.primeFactors \ k.primeFactors
  let t := k.primeFactors \ n.primeFactors
  have hpn : p ∣ n := dvd_trans (by exact ⟨p, by ring⟩ : p ∣ p ^ 2) hsq
  have hps : p ∈ s := Finset.mem_sdiff.mpr
    ⟨hp.mem_primeFactors hpn hn.ne', fun h => hpk (Nat.dvd_of_mem_primeFactors h)⟩
  have hrestprime : ∀ q ∈ s.erase p, q.Prime := fun _ hq =>
    Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp (Finset.mem_erase.mp hq).2).1
  have hrestpos := supportRadical_pos hrestprime
  have hnotrest : ¬ p ∣ supportRadical (s.erase p) := by
    intro h
    have hmem := hp.mem_primeFactors h hrestpos.ne'
    rw [primeFactors_supportRadical hrestprime] at hmem
    exact Finset.notMem_erase p s hmem
  have herase : p * supportRadical (s.erase p) = supportRadical s :=
    Finset.mul_prod_erase s (fun q => q) hps
  obtain ⟨u, hu⟩ := hsq
  have hbalance := support_exchange_balance hn hk hphi
  change k * supportRadical s * supportPredecessorProduct t =
    n * supportRadical t * supportPredecessorProduct s at hbalance
  have hcancel : (k * supportRadical (s.erase p)) * supportPredecessorProduct t =
      p * (u * supportRadical t * supportPredecessorProduct s) := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    calc
      p * ((k * supportRadical (s.erase p)) * supportPredecessorProduct t) =
          k * supportRadical s * supportPredecessorProduct t := by rw [← herase]; ring
      _ = n * supportRadical t * supportPredecessorProduct s := hbalance
      _ = p * (p * (u * supportRadical t * supportPredecessorProduct s)) := by
        rw [hu]; ring
  exact (hp.dvd_mul.mp ⟨_, hcancel⟩).resolve_left (hp.not_dvd_mul hpk hnotrest)

theorem exists_new_prime_above_removed {n k p : ℕ}
    (hn : 0 < n) (hk : 0 < k) (hphi : k.totient = n.totient)
    (hp : p.Prime) (hsq : p ^ 2 ∣ n) (hpk : ¬ p ∣ k) :
    ∃ q : ℕ, q.Prime ∧ q ∣ k ∧ ¬ q ∣ n ∧ p ∣ q - 1 ∧ p < q := by
  have hprod := removed_prime_dvd_new_predecessors hn hk hphi hp hsq hpk
  have hex : ∃ q ∈ k.primeFactors \ n.primeFactors, p ∣ q - 1 := by
    let t := k.primeFactors \ n.primeFactors
    change p ∣ ∏ q ∈ t, (q - 1) at hprod
    change ∃ q ∈ t, p ∣ q - 1
    revert hprod
    induction t using Finset.induction_on with
    | empty =>
        intro hprod
        exact (hp.not_dvd_one (by simpa using hprod)).elim
    | @insert q t hqt ih =>
        intro hprod
        rw [Finset.prod_insert hqt] at hprod
        rcases hp.dvd_mul.mp hprod with hq | ht
        · exact ⟨q, Finset.mem_insert_self q t, hq⟩
        · obtain ⟨r, hr, hpr⟩ := ih ht
          exact ⟨r, Finset.mem_insert_of_mem hr, hpr⟩
  obtain ⟨q, hq, hpq⟩ := hex
  obtain ⟨hqk, hqn⟩ := Finset.mem_sdiff.mp hq
  have hprime := Nat.prime_of_mem_primeFactors hqk
  have hpredpos : 0 < q - 1 := by have := hprime.two_le; omega
  have hle := Nat.le_of_dvd hpredpos hpq
  exact ⟨q, hprime, Nat.dvd_of_mem_primeFactors hqk,
    fun h => hqn (hprime.mem_primeFactors h hn.ne'), hpq, by omega⟩

/-- 素数乘法能提升仍含该素数的原像，因此反例排除所有这类不同原像。 -/
theorem Counterexample.factor_fiber_avoids_prime {p a b : ℕ}
    (hn : Counterexample (p * a)) (hp : p.Prime) (hpa : p ∣ a)
    (hb : 0 < b) (hne : b ≠ a) (hphi : b.totient = a.totient) : ¬ p ∣ b := by
  intro hpb
  have heq : p * b = p * a := hn.unique (Nat.mul_pos hp.pos hb) (by
    rw [Nat.totient_mul_of_prime_of_dvd hp hpb,
      Nat.totient_mul_of_prime_of_dvd hp hpa, hphi])
  exact hne (Nat.eq_of_mul_eq_mul_left hp.pos heq)

/-- 最小反例的约数所对应的原像中，外部素数至多出现一次。 -/
theorem LeastCounterexample.divisor_fiber_external_prime_not_sq_dvd {n a b q : ℕ}
    (hn : LeastCounterexample n) (han : a ∣ n) (hphi : b.totient = a.totient)
    (hq : q.Prime) (hqn : ¬ q ∣ n) : ¬ q ^ 2 ∣ b := by
  intro hsq
  have hqphi : q ∣ (q ^ 2).totient := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.totient_prime_pow_succ hq]
    simp only [pow_one]
    exact dvd_mul_right q (q - 1)
  have hqbphi : q ∣ b.totient := dvd_trans hqphi (Nat.totient_dvd_of_dvd hsq)
  rw [hphi] at hqbphi
  exact hqn (hn.totient_support q hq
    (dvd_trans hqbphi (Nat.totient_dvd_of_dvd han)))

/-- 最小反例中的素数立方产生一个较小原像问题，并强制出现更大的外部素数。 -/
theorem LeastCounterexample.prime_cube_descent {n p : ℕ}
    (hn : LeastCounterexample n) (hp : p.Prime) (hcube : p ^ 3 ∣ n) :
    ∃ a b q : ℕ, n = p * a ∧ 0 < a ∧ p ^ 2 ∣ a ∧
      0 < b ∧ b ≠ a ∧ b.totient = a.totient ∧ ¬ p ∣ b ∧
      q.Prime ∧ q ∣ b ∧ ¬ q ∣ n ∧ ¬ q ^ 2 ∣ b ∧ p ∣ q - 1 ∧ p < q := by
  obtain ⟨u, hu⟩ := hcube
  let a := p ^ 2 * u
  have hna : n = p * a := by dsimp [a]; rw [hu]; ring
  have hmulpos : 0 < p * a := by rw [← hna]; exact hn.1.1
  have hapos : 0 < a := Nat.pos_of_mul_pos_left hmulpos
  have hsqa : p ^ 2 ∣ a := ⟨u, rfl⟩
  have hpa : p ∣ a := dvd_trans (by exact ⟨p, by ring⟩ : p ∣ p ^ 2) hsqa
  have halt : a < n := by have := hp.two_le; rw [hna]; nlinarith
  have hmate : HasMate a := by
    by_contra h
    have := hn.2 a ⟨hapos, h⟩
    omega
  obtain ⟨b, hb, hbne, hbphi⟩ := hmate
  have hN : Counterexample (p * a) := by simpa [← hna] using hn.1
  have hpb := hN.factor_fiber_avoids_prime hp hpa hb hbne hbphi
  obtain ⟨q, hq, hqb, hqa, hpq, hlt⟩ :=
    exists_new_prime_above_removed hapos hb hbphi hp hsqa hpb
  have hqn : ¬ q ∣ n := by
    rw [hna]
    intro h
    rcases hq.dvd_mul.mp h with hqp | hqa'
    · have heq := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
      omega
    · exact hqa hqa'
  have han : a ∣ n := ⟨p, by rw [hna]; ring⟩
  have hqnosq := hn.divisor_fiber_external_prime_not_sq_dvd han hbphi hq hqn
  exact ⟨a, b, q, hna, hapos, hsqa, hb, hbne, hbphi, hpb, hq, hqb, hqn,
    hqnosq, hpq, hlt⟩

end Carmichael

#print axioms Carmichael.support_exchange_balance
#print axioms Carmichael.removed_prime_dvd_new_predecessors
#print axioms Carmichael.exists_new_prime_above_removed
#print axioms Carmichael.Counterexample.factor_fiber_avoids_prime
#print axioms Carmichael.LeastCounterexample.divisor_fiber_external_prime_not_sq_dvd
#print axioms Carmichael.LeastCounterexample.prime_cube_descent
