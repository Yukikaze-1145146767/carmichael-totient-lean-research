import CTC.Reduction

namespace Carmichael

/-!
The odd part of the inverse totient fibre above `4 * a`.

The only use of the 2-adic decomposition below is the elementary
`Nat.exists_eq_two_pow_mul_odd` theorem.  In particular, this file does not
introduce a counting function for totient fibres.
-/

def OddPositive (n : ℕ) : Prop := 0 < n ∧ Odd n

theorem totient_two_pow_mul_odd_pos {k b : ℕ} (hk : 0 < k) (hb : Odd b) :
    (2 ^ k * b).totient = 2 ^ (k - 1) * b.totient := by
  have hcop : Nat.Coprime (2 ^ k) b :=
    (Nat.prime_two.coprime_pow_of_not_dvd hb.not_two_dvd_nat).symm
  rw [Nat.totient_mul hcop, Nat.totient_prime_pow Nat.prime_two hk]
  norm_num

theorem totient_four_mul_odd {a : ℕ} (ha : Odd a) :
    (4 * a).totient = 2 * a.totient := by
  calc
    (4 * a).totient = (2 * (2 * a)).totient := by
      congr 1
      omega
    _ = 2 * (2 * a).totient :=
      Nat.totient_mul_of_prime_of_dvd Nat.prime_two (dvd_mul_right 2 a)
    _ = 2 * a.totient := by rw [Nat.totient_two_mul_of_odd ha]

theorem hasMate_four_mul_odd_iff {a : ℕ} (ha : OddPositive a) :
    HasMate (4 * a) ↔
      (∃ b : ℕ, OddPositive b ∧ b.totient = 2 * a.totient) ∨
      (∃ b : ℕ, OddPositive b ∧ b ≠ a ∧ b.totient = a.totient) ∨
      (∃ b j : ℕ, OddPositive b ∧ 1 ≤ j ∧
        2 ^ j * b.totient = a.totient) := by
  have htarget : (4 * a).totient = 2 * a.totient :=
    totient_four_mul_odd ha.2
  constructor
  · rintro ⟨x, hxpos, hxne, hxphi⟩
    have hxphi' : x.totient = 2 * a.totient := hxphi.trans htarget
    obtain ⟨k, b, hbodd, hx⟩ :=
      Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt hxpos)
    have hbpos : 0 < b := by
      have hbne : b ≠ 0 := by
        intro hb0
        apply Nat.ne_of_gt hxpos
        rw [hx, hb0, Nat.mul_zero]
      exact Nat.pos_of_ne_zero hbne
    by_cases hk0 : k = 0
    · subst k
      left
      refine ⟨b, ⟨hbpos, hbodd⟩, ?_⟩
      simpa [hx] using hxphi'
    by_cases hk1 : k = 1
    · subst k
      left
      refine ⟨b, ⟨hbpos, hbodd⟩, ?_⟩
      simpa [hx, Nat.totient_two_mul_of_odd hbodd] using hxphi'
    by_cases hk2 : k = 2
    · subst k
      right
      left
      refine ⟨b, ⟨hbpos, hbodd⟩, ?_, ?_⟩
      · intro hba
        apply hxne
        calc
          x = 2 ^ 2 * b := hx
          _ = 4 * a := by simp [hba]
      · have hform :=
          totient_two_pow_mul_odd_pos (k := 2) (b := b) (by omega) hbodd
        have heq : 2 * b.totient = 2 * a.totient := by
          calc
            2 * b.totient = (2 ^ 2 * b).totient := by simpa using hform.symm
            _ = x.totient := by rw [← hx]
            _ = 2 * a.totient := hxphi'
        omega
    have hk3 : 3 ≤ k := by omega
    have hkpos : 0 < k := by omega
    let j := k - 2
    have hj : 1 ≤ j := by
      dsimp [j]
      omega
    have hform := totient_two_pow_mul_odd_pos hkpos hbodd
    have heq : 2 ^ (k - 1) * b.totient = 2 * a.totient := by
      calc
        2 ^ (k - 1) * b.totient = (2 ^ k * b).totient := hform.symm
        _ = x.totient := by rw [← hx]
        _ = 2 * a.totient := hxphi'
    have hsub : k - 1 = 1 + j := by
      dsimp [j]
      omega
    have hpow : 2 ^ (k - 1) = 2 * 2 ^ j := by
      rw [hsub, pow_add]
      norm_num
    have hcancel : 2 ^ j * b.totient = a.totient := by
      let t : ℕ := 2 ^ j * b.totient
      have ht : 2 * t = 2 * a.totient := by
        calc
          2 * t = 2 ^ (k - 1) * b.totient := by
            dsimp [t]
            rw [hpow]
            ring
          _ = 2 * a.totient := heq
      have hta : t = a.totient := by omega
      simpa [t] using hta
    right
    right
    exact ⟨b, j, ⟨hbpos, hbodd⟩, hj, hcancel⟩
  · intro h
    rcases h with hfirst | hrest
    · rcases hfirst with ⟨b, hb, hphi⟩
      refine ⟨b, hb.1, ?_, ?_⟩
      · intro hba
        apply hb.2.not_two_dvd_nat
        rw [hba]
        exact ⟨2 * a, by omega⟩
      · calc
          b.totient = 2 * a.totient := hphi
          _ = (4 * a).totient := htarget.symm
    · rcases hrest with hsecond | hthird
      · rcases hsecond with ⟨b, hb, hba, hphi⟩
        refine ⟨4 * b, Nat.mul_pos (by omega) hb.1, ?_, ?_⟩
        · intro heq
          apply hba
          omega
        · calc
            (4 * b).totient = 2 * b.totient := totient_four_mul_odd hb.2
            _ = 2 * a.totient := by rw [hphi]
            _ = (4 * a).totient := htarget.symm
      · rcases hthird with ⟨b, j, hb, hj, hphi⟩
        refine ⟨2 ^ (j + 2) * b, ?_, ?_, ?_⟩
        · exact Nat.mul_pos (pow_pos (by omega) _) hb.1
        · intro heq
          have hj0 : j ≠ 0 := by omega
          have heq4 : 4 * (2 ^ j * b) = 4 * a := by
            calc
              4 * (2 ^ j * b) = 2 ^ (2 + j) * b := by
                rw [pow_add]
                ring
              _ = 2 ^ (j + 2) * b := by
                rw [show 2 + j = j + 2 by omega]
              _ = 4 * a := heq
          let t : ℕ := 2 ^ j * b
          have ht : 4 * t = 4 * a := by simpa [t] using heq4
          have hta : t = a := by omega
          have h2t : 2 ∣ t := by
            dsimp [t]
            obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero hj0
            rw [hj']
            refine ⟨2 ^ j' * b, ?_⟩
            simp [pow_succ, Nat.mul_comm, Nat.mul_left_comm]
          apply ha.2.not_two_dvd_nat
          rw [← hta]
          exact h2t
        · calc
            (2 ^ (j + 2) * b).totient =
                2 ^ ((j + 2) - 1) * b.totient :=
              totient_two_pow_mul_odd_pos (by omega) hb.2
            _ = 2 * (2 ^ j * b.totient) := by
              have hsub : (j + 2) - 1 = j + 1 := by omega
              rw [hsub, pow_succ]
              ring
            _ = 2 * a.totient := by rw [hphi]
            _ = (4 * a).totient := htarget.symm

def OddFiberCore : Prop :=
  ∀ a : ℕ, OddPositive a →
    (∀ b : ℕ, OddPositive b → b.totient = a.totient → b = a) →
    (¬ ∃ b j : ℕ, OddPositive b ∧ 1 ≤ j ∧
      2 ^ j * b.totient = a.totient) →
    ∃ c : ℕ, OddPositive c ∧ c.totient = 2 * a.totient

theorem conjecture_iff_odd_fiber_core :
    Conjecture ↔ OddFiberCore := by
  constructor
  · intro h a ha huniq hnoj
    have hm : HasMate (4 * a) := h (4 * a) (Nat.mul_pos (by omega) ha.1)
    rcases (hasMate_four_mul_odd_iff ha).1 hm with hfirst | hrest
    · exact hfirst
    · rcases hrest with hsecond | hthird
      · exfalso
        rcases hsecond with ⟨b, hb, hba, hphi⟩
        exact hba (huniq b hb hphi)
      · exfalso
        exact hnoj hthird
  · intro h
    apply (conjecture_iff_mod_eight_four).2
    intro n hn hmod
    have hmod4 : n % 4 = 0 := by
      calc
        n % 4 = (n % 8) % 4 :=
          (Nat.mod_mod_of_dvd n (by norm_num : 4 ∣ 8)).symm
        _ = 0 := by simp [hmod]
    obtain ⟨a, rfl⟩ := Nat.dvd_of_mod_eq_zero hmod4
    have ha : OddPositive a := by
      constructor
      · omega
      · rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
        rintro ⟨q, hqa⟩
        have h8 : 8 ∣ 4 * a := by
          refine ⟨q, ?_⟩
          calc
            4 * a = 4 * (2 * q) := by rw [hqa]
            _ = 8 * q := by ring
        have hzero : (4 * a) % 8 = 0 := Nat.mod_eq_zero_of_dvd h8
        omega
    by_cases huniq :
        ∀ b : ℕ, OddPositive b → b.totient = a.totient → b = a
    · by_cases hnoj :
          ¬ ∃ b j : ℕ, OddPositive b ∧ 1 ≤ j ∧
            2 ^ j * b.totient = a.totient
      · have hc := h a ha huniq hnoj
        exact (hasMate_four_mul_odd_iff ha).2 (Or.inl hc)
      · have hthird :
            ∃ b j : ℕ, OddPositive b ∧ 1 ≤ j ∧
              2 ^ j * b.totient = a.totient := by
          by_contra hnot
          exact hnoj hnot
        exact (hasMate_four_mul_odd_iff ha).2 (Or.inr (Or.inr hthird))
    · have hsecond :
          ∃ b : ℕ, OddPositive b ∧ b ≠ a ∧ b.totient = a.totient := by
        by_contra hnot
        apply huniq
        intro b hb hphi
        by_contra hba
        apply hnot
        exact ⟨b, hb, hba, hphi⟩
      exact (hasMate_four_mul_odd_iff ha).2 (Or.inr (Or.inl hsecond))

end Carmichael

#print axioms Carmichael.hasMate_four_mul_odd_iff
#print axioms Carmichael.conjecture_iff_odd_fiber_core
