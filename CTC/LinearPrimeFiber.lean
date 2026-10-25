import CTC.ReplacementDescent
import CTC.SupportRigidity

namespace Carmichael

theorem linear_replacement_lt {p t : ℕ} (hp : p.Prime) (ht : 0 < t) :
    (p - 1) * t < p * t := by
  have := hp.two_le
  have : p - 1 < p := by omega
  exact Nat.mul_lt_mul_of_pos_right this ht

/-- 一个素因子只出现一次，其余部分平方丰满时，旧支持集内恰有两个原像。 -/
theorem linear_prime_internal_fiber {p t k : ℕ} (hp : p.Prime) (ht : 0 < t)
    (hpt : ¬ p ∣ t)
    (hsqt : ∀ q : ℕ, q.Prime → q ∣ t → q ^ 2 ∣ t)
    (hpred : PrimeSupportLE (p - 1) t) :
    (0 < k ∧ k.totient = (p * t).totient ∧ PrimeSupportLE k (p * t)) ↔
      k = p * t ∨ k = (p - 1) * t := by
  have hpredpos : 0 < p - 1 := by have := hp.two_le; omega
  have hapos := Nat.mul_pos hp.pos ht
  have hbpos := Nat.mul_pos hpredpos ht
  have hbphi : ((p - 1) * t).totient = (p * t).totient := by
    rw [totient_mul_of_prime_support hpred,
      Nat.totient_mul_of_prime_of_not_dvd hp hpt]
  have hbsupport : PrimeSupportLE ((p - 1) * t) t := by
    intro q hq hqb
    exact (hq.dvd_mul.mp hqb).elim (hpred q hq) id
  constructor
  · rintro ⟨hk, hphi, hs⟩
    by_cases hpk : p ∣ k
    · left
      have hnpos : 0 < p ^ 2 * t := Nat.mul_pos (pow_pos hp.pos 2) ht
      have hsqn : ∀ q : ℕ, q.Prime → q ∣ p ^ 2 * t → q ^ 2 ∣ p ^ 2 * t := by
        intro q hq hqn
        rcases hq.dvd_mul.mp hqn with hqp | hqt
        · have heq := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqp)
          subst q
          exact dvd_mul_right (p ^ 2) t
        · exact dvd_mul_of_dvd_right (hsqt q hq hqt) (p ^ 2)
      have hadvd : p * t ∣ p ^ 2 * t := ⟨p, by ring⟩
      have hspk : PrimeSupportLE (p * k) (p ^ 2 * t) := by
        intro q hq hqpk
        rcases hq.dvd_mul.mp hqpk with hqp | hqk
        · exact dvd_trans (dvd_mul_of_dvd_left hqp t) hadvd
        · exact dvd_trans (hs q hq hqk) hadvd
      have hnphi : (p ^ 2 * t).totient = p * (p * t).totient := by
        have heq : p ^ 2 * t = p * (p * t) := by ring
        rw [heq, Nat.totient_mul_of_prime_of_dvd hp (dvd_mul_right p t)]
      have hpkphi : (p * k).totient = (p ^ 2 * t).totient := by
        rw [Nat.totient_mul_of_prime_of_dvd hp hpk, hphi, hnphi]
      have heq := eq_of_totient_eq_of_squarefull_support hnpos
        (Nat.mul_pos hp.pos hk) hsqn hspk hpkphi
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      calc
        p * k = p ^ 2 * t := heq
        _ = p * (p * t) := by ring
    · right
      have hsqb : ∀ q : ℕ, q.Prime → q ∣ (p - 1) * t → q ^ 2 ∣ (p - 1) * t := by
        intro q hq hqb
        exact dvd_mul_of_dvd_right (hsqt q hq (hbsupport q hq hqb)) (p - 1)
      have hskb : PrimeSupportLE k ((p - 1) * t) := by
        intro q hq hqk
        rcases hq.dvd_mul.mp (hs q hq hqk) with hqp | hqt
        · have heq := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
          exact (hpk (heq ▸ hqk)).elim
        · exact dvd_mul_of_dvd_right hqt (p - 1)
      exact eq_of_totient_eq_of_squarefull_support hbpos hk hsqb hskb (hphi.trans hbphi.symm)
  · rintro (rfl | rfl)
    · exact ⟨hapos, rfl, fun _ _ h => h⟩
    · exact ⟨hbpos, hbphi, fun q hq hqb =>
        dvd_mul_of_dvd_right (hbsupport q hq hqb) p⟩

/-- 最小反例中指数恰为二的素数，除去一次后具有精确的旧支持集原像分类。 -/
theorem LeastCounterexample.prime_square_internal_fiber {n p t k : ℕ}
    (hn : LeastCounterexample n) (hp : p.Prime) (hnt : n = p ^ 2 * t)
    (hpt : ¬ p ∣ t) :
    (0 < k ∧ k.totient = (p * t).totient ∧ PrimeSupportLE k n) ↔
      k = p * t ∨ k = (p - 1) * t := by
  have hmulpos : 0 < p ^ 2 * t := by rw [← hnt]; exact hn.1.1
  have ht : 0 < t := Nat.pos_of_mul_pos_left hmulpos
  have hpn : p ∣ n := by rw [hnt]; exact ⟨p * t, by ring⟩
  have hsqt : ∀ q : ℕ, q.Prime → q ∣ t → q ^ 2 ∣ t := by
    intro q hq hqt
    have hne : q ≠ p := fun h => hpt (h ▸ hqt)
    have hqn : q ∣ n := by rw [hnt]; exact dvd_mul_of_dvd_right hqt (p ^ 2)
    have hsq := hn.prime_square_dvd hq hqn
    rw [hnt] at hsq
    exact (((Nat.coprime_primes hq hp).mpr hne).pow 2 2).dvd_of_dvd_mul_left hsq
  have hpred : PrimeSupportLE (p - 1) t := by
    intro q hq hqpred
    have hqn := hn.predecessor_support hp hpn q hq hqpred
    rw [hnt] at hqn
    rcases hq.dvd_mul.mp hqn with hqp | hqt
    · have heq := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqp)
      subst q
      have hpos : 0 < p - 1 := by have := hp.two_le; omega
      have := Nat.le_of_dvd hpos hqpred
      omega
    · exact hqt
  have hnsupport : PrimeSupportLE n (p * t) := by
    intro q hq hqn
    rw [hnt] at hqn
    rcases hq.dvd_mul.mp hqn with hqp | hqt
    · exact dvd_mul_of_dvd_left (hq.dvd_of_dvd_pow hqp) t
    · exact dvd_mul_of_dvd_right hqt p
  have hadvd : p * t ∣ n := ⟨p, by rw [hnt]; ring⟩
  constructor
  · rintro ⟨hk, hphi, hs⟩
    exact (linear_prime_internal_fiber hp ht hpt hsqt hpred).mp
      ⟨hk, hphi, fun q hq hqk => hnsupport q hq (hs q hq hqk)⟩
  · intro h
    obtain ⟨hk, hphi, hs⟩ := (linear_prime_internal_fiber hp ht hpt hsqt hpred).mpr h
    exact ⟨hk, hphi, fun q hq hqk => dvd_trans (hs q hq hqk) hadvd⟩

end Carmichael

#print axioms Carmichael.linear_replacement_lt
#print axioms Carmichael.linear_prime_internal_fiber
#print axioms Carmichael.LeastCounterexample.prime_square_internal_fiber
