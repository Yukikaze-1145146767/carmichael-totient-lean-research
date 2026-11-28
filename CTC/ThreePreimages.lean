import CTC.SmallerTotientFiber
import CTC.UniversalTotientMultiplier

namespace Carmichael

/-- For an exact odd prime square in a least counterexample, stripping the
square leaves a totient value with one preimage coprime to the prime and at
least two distinct preimages divisible by it. -/
theorem LeastCounterexample.three_preimages_of_exact_prime_square {p w : ℕ}
    (hn : LeastCounterexample (p ^ 2 * w)) (hp : p.Prime) (hpOdd : Odd p)
    (hw : ¬ p ∣ w) (hMultiplier : SupportedTotientMultiplier ((p - 1) ^ 2)) :
    (∀ y : ℕ, 0 < y → ¬ p ∣ y → y.totient = w.totient → y = w) ∧
      ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ p ∣ a ∧ p ∣ b ∧ a ≠ b ∧
        a.totient = w.totient ∧ b.totient = w.totient := by
  have hwPos : 0 < w := Nat.pos_of_mul_pos_left hn.1.1
  have squarePos : 0 < p ^ 2 := pow_pos hp.pos 2
  have uniqueCoprime : ∀ y : ℕ, 0 < y → ¬ p ∣ y → y.totient = w.totient → y = w := by
    intro y hy hpy hyTotient
    have hsame : (p ^ 2 * y).totient = (p ^ 2 * w).totient := by
      rw [Nat.totient_mul ((hp.coprime_iff_not_dvd.mpr hpy).pow_left 2),
        Nat.totient_mul ((hp.coprime_iff_not_dvd.mpr hw).pow_left 2), hyTotient]
    exact Nat.eq_of_mul_eq_mul_left squarePos (hn.1.unique (Nat.mul_pos squarePos hy) hsame)
  have hwLt : w < p ^ 2 * w := by
    have squareGt : 1 < p ^ 2 := one_lt_pow' hp.one_lt (by decide)
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right squareGt hwPos
  have hwMate : HasMate w := by
    by_contra h
    exact (not_le_of_gt hwLt) (hn.2 w ⟨hwPos, h⟩)
  obtain ⟨a, ha, haNe, haTotient⟩ := hwMate
  have hpa : p ∣ a := by
    by_contra h
    exact haNe (uniqueCoprime a ha h haTotient)
  have parentTotient : (p ^ 2 * w).totient = (p - 1) * (p * w.totient) := by
    rw [Nat.totient_mul ((hp.coprime_iff_not_dvd.mpr hw).pow_left 2),
      Nat.totient_prime_pow_succ hp 1, pow_one]
    ring
  have scaledTotient : (p * a).totient = p * w.totient := by
    rw [Nat.totient_mul_of_prime_of_dvd hp hpa, haTotient]
  have scaledDvd : (p * a).totient ∣ (p ^ 2 * w).totient := by
    rw [scaledTotient, parentTotient]
    exact Nat.dvd_mul_left _ _
  have predecessorGt : 1 < p - 1 := by
    have twoLe := hp.two_le
    obtain ⟨k, hk⟩ := hpOdd
    omega
  have scaledLt : (p * a).totient < (p ^ 2 * w).totient := by
    rw [scaledTotient, parentTotient]
    have hpos := Nat.mul_pos hp.pos (Nat.totient_pos.mpr hwPos)
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right predecessorGt hpos
  obtain ⟨y, hy, hyNe, hyTotient⟩ :=
    hn.hasMate_of_totient_proper_divisor (Nat.mul_pos hp.pos ha) scaledDvd scaledLt.ne
  have hyScaled := hyTotient.trans scaledTotient
  have hpy : p ∣ y := by
    by_contra h
    have hsame : (p * y).totient = (p ^ 2 * w).totient := by
      rw [Nat.totient_mul_of_prime_of_not_dvd hp h, hyScaled, parentTotient]
    have heq : p * y = p * (p * w) := by
      simpa only [pow_two, mul_assoc] using hn.1.unique (Nat.mul_pos hp.pos hy) hsame
    exact h ⟨w, Nat.eq_of_mul_eq_mul_left hp.pos heq⟩
  obtain ⟨b, rfl⟩ := hpy
  have hb : 0 < b := Nat.pos_of_mul_pos_left hy
  have hpb : p ∣ b := by
    by_contra h
    rw [Nat.totient_mul_of_prime_of_not_dvd hp h] at hyScaled
    have htarget : (p - 1) ^ 2 * b.totient = (p ^ 2 * w).totient := by
      rw [parentTotient, ← hyScaled]
      ring
    obtain ⟨k, hk, hkSupport, hkTotient⟩ := hMultiplier b hb
    have hpPred : ¬ p ∣ p - 1 :=
      Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hp.one_lt) (Nat.sub_lt hp.pos Nat.one_pos)
    have hpk : ¬ p ∣ k := fun hd => hpPred (hp.dvd_of_dvd_pow (hkSupport p hp hd))
    have hpProduct : p ∣ k * b := by
      rw [hn.1.unique (Nat.mul_pos hk hb) (hkTotient.trans htarget), pow_two, mul_assoc]
      exact Nat.dvd_mul_right _ _
    exact hp.not_dvd_mul hpk h hpProduct
  have hbTotient : b.totient = w.totient := by
    rw [Nat.totient_mul_of_prime_of_dvd hp hpb] at hyScaled
    exact Nat.eq_of_mul_eq_mul_left hp.pos hyScaled
  have hab : a ≠ b := fun h => hyNe (congrArg (fun t => p * t) h.symm)
  exact ⟨uniqueCoprime, a, b, ha, hb, hpa, hpb, hab, haTotient, hbTotient⟩

theorem LeastCounterexample.three_preimages_of_exact_127_square {w : ℕ}
    (hn : LeastCounterexample (127 ^ 2 * w)) (hw : ¬ 127 ∣ w) :
    (∀ y : ℕ, 0 < y → ¬ 127 ∣ y → y.totient = w.totient → y = w) ∧
      ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ 127 ∣ a ∧ 127 ∣ b ∧ a ≠ b ∧
        a.totient = w.totient ∧ b.totient = w.totient := by
  have support2 : SupportedTotientMultiplier 2 :=
    supportedMultiplier_prime_step Nat.prime_two 1 (by decide)
      supportedMultiplier_one supportedMultiplier_one
  have support4 : SupportedTotientMultiplier 4 :=
    supportedMultiplier_prime_step Nat.prime_two 2 (by decide)
      supportedMultiplier_one supportedMultiplier_one
  have prime3 : Nat.Prime 3 := by decide
  have support54 : SupportedTotientMultiplier 54 :=
    supportedMultiplier_prime_step prime3 3 (by decide) supportedMultiplier_one support2
  have support324 : SupportedTotientMultiplier 324 :=
    supportedMultiplier_prime_step prime3 4 (by decide) support2 support4
  exact hn.three_preimages_of_exact_prime_square (by decide) (by decide) hw
    (supportedMultiplier_prime_step (by decide : Nat.Prime 7) 2 (by decide)
      support54 support324)

end Carmichael

#print axioms Carmichael.LeastCounterexample.three_preimages_of_exact_prime_square
#print axioms Carmichael.LeastCounterexample.three_preimages_of_exact_127_square
