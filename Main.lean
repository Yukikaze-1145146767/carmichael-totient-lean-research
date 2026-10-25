import CTC

/-! Initial CTC formalization scaffold.

This file deliberately states the positive-integer version of the conjecture.
It is a research target, not a claimed proof.
-/

def TotientHasPositivePreimage (m : ℕ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ n.totient = m

def CTC : Prop :=
  ∀ m : ℕ, TotientHasPositivePreimage m →
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a ≠ b ∧
      a.totient = m ∧ b.totient = m

example : Nat.totient 1 = Nat.totient 2 := by
  simp

