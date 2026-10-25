import CTC.CollectiveDescent
import CTC.Propagation

/-!
The classical least-counterexample reduction: its prime support is closed under
prime divisors of predecessors, and every prime divisor occurs at least twice.
This proves necessary conditions, not the nonexistence of such a counterexample.
-/

namespace Carmichael

/-- Remove all full prime-power factors whose predecessor is divisible by `q`.
The remaining coprime factor has totient not divisible by `q`. -/
theorem exists_coprime_split_totient_avoid {q n : ℕ} (hq : q.Prime)
    (hn : 0 < n) (hqn : ¬ q ∣ n) :
    ∃ d a : ℕ, n = d * a ∧ d.Coprime a ∧
      (∀ p : ℕ, p.Prime → p ∣ d → q ∣ p - 1) ∧ ¬ q ∣ a.totient := by
  revert hn hqn
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => intro hn; omega
  | one =>
      intro _ _
      refine ⟨1, 1, by simp, by simp, ?_, ?_⟩
      · intro p hp hpd
        exact (hp.not_dvd_one hpd).elim
      · simpa using hq.not_dvd_one
  | prime_pow p k hp hk =>
      intro _ hqn
      by_cases hpred : q ∣ p - 1
      · refine ⟨p ^ k, 1, by simp, by simp, ?_, ?_⟩
        · intro r hr hrd
          have hrp : r = p :=
            ((Nat.dvd_prime hp).mp (hr.dvd_of_dvd_pow hrd)).resolve_left hr.ne_one
          simpa [hrp] using hpred
        · simpa using hq.not_dvd_one
      · refine ⟨1, p ^ k, by simp, by simp, ?_, ?_⟩
        · intro r hr hrd
          exact (hr.not_dvd_one hrd).elim
        · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
          rw [Nat.totient_prime_pow_succ hp]
          intro h
          rcases hq.dvd_mul.mp h with hpow | hpred'
          · apply hqn
            simpa [pow_succ] using dvd_mul_of_dvd_left hpow p
          · exact hpred hpred'
  | coprime m k hm hk hmk ihm ihk =>
      intro _ hqn
      have hqm : ¬ q ∣ m := fun h => hqn (dvd_mul_of_dvd_left h k)
      have hqk : ¬ q ∣ k := fun h => hqn (dvd_mul_of_dvd_right h m)
      obtain ⟨d, a, rfl, hda, hd, ha⟩ := ihm (by omega) hqm
      obtain ⟨e, b, rfl, heb, he, hb⟩ := ihk (by omega) hqk
      simp only [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right] at hmk
      obtain ⟨⟨_, hae⟩, hdb, hab⟩ := hmk
      refine ⟨d * e, a * b, by ring, ?_, ?_, ?_⟩
      · simp only [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right]
        exact ⟨⟨hda, hae.symm⟩, hdb, heb⟩
      · intro p hp hpd
        rcases hp.dvd_mul.mp hpd with hpd | hpe
        · exact hd p hp hpd
        · exact he p hp hpe
      · rw [Nat.totient_mul hab]
        intro h
        rcases hq.dvd_mul.mp h with hqa | hqb
        · exact ha hqa
        · exact hb hqb

/-- Least among all positive counterexamples, not merely among odd inputs. -/
def LeastCounterexample (n : ℕ) : Prop :=
  Counterexample n ∧ ∀ k : ℕ, Counterexample k → n ≤ k

theorem LeastCounterexample.totient_support {n : ℕ} (hn : LeastCounterexample n) :
    PrimeSupportLE n.totient n := by
  intro q hq hqphi
  by_contra hqn
  obtain ⟨d, a, hnda, hda, hd, ha⟩ :=
    exists_coprime_split_totient_avoid hq hn.1.1 hqn
  have hdpos : 0 < d := by
    have hpos : 0 < d * a := by simpa [← hnda] using hn.1.1
    exact Nat.pos_of_mul_pos_right hpos
  have hpred : ∀ p : ℕ, p.Prime → p ∣ d → ¬ p - 1 ∣ a.totient := by
    intro p hp hpd hdiv
    exact ha (dvd_trans (hd p hp hpd) hdiv)
  have hN : Counterexample (d * a) := by simpa [← hnda] using hn.1
  have hac : Counterexample a :=
    hN.descend_mul_of_coprime_of_prime_pred_not_dvd hdpos hda hpred
  have han : a ∣ n := ⟨d, by rw [hnda]; ring⟩
  have hna : n = a := Nat.le_antisymm (hn.2 a hac) (Nat.le_of_dvd hn.1.1 han)
  exact ha (by simpa [← hna] using hqphi)

theorem LeastCounterexample.predecessor_support {n p : ℕ}
    (hn : LeastCounterexample n) (hp : p.Prime) (hpn : p ∣ n) :
    PrimeSupportLE (p - 1) n := by
  intro q hq hqp
  apply hn.totient_support q hq
  apply dvd_trans hqp
  simpa [Nat.totient_prime hp] using Nat.totient_dvd_of_dvd hpn

theorem LeastCounterexample.prime_square_dvd {n p : ℕ}
    (hn : LeastCounterexample n) (hp : p.Prime) (hpn : p ∣ n) :
    p ^ 2 ∣ n :=
  hn.1.prime_sq_dvd hp hpn (hn.predecessor_support hp hpn)

theorem LeastCounterexample.prime_square_dvd_of_dvd_totient {n p : ℕ}
    (hn : LeastCounterexample n) (hp : p.Prime) (hpt : p ∣ n.totient) :
    p ^ 2 ∣ n :=
  hn.prime_square_dvd hp (hn.totient_support p hp hpt)

theorem exists_least_counterexample (h : ¬ Conjecture) :
    ∃ n : ℕ, LeastCounterexample n := by
  classical
  have hex : ∃ n, Counterexample n := by
    by_contra hnone
    exact h (conjecture_iff_no_counterexample.mpr hnone)
  exact ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min' hex hk⟩

end Carmichael

#print axioms Carmichael.exists_coprime_split_totient_avoid
#print axioms Carmichael.LeastCounterexample.totient_support
#print axioms Carmichael.LeastCounterexample.prime_square_dvd
#print axioms Carmichael.LeastCounterexample.prime_square_dvd_of_dvd_totient
#print axioms Carmichael.exists_least_counterexample
