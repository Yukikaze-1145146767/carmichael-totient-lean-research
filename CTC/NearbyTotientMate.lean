import CTC.Basic
import CTC.TrialDivision

namespace Carmichael

private def HasNearbyEvenMate (x : ℕ) : Prop :=
  ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ Even y ∧ y.totient = x.totient ∧
    2 * x ≤ 3 * y ∧ 2 * y ≤ 3 * x

/-- An equal-totient replacement survives multiplication by a common cofactor
whose prime divisors occur in both blocks or in neither. -/
private theorem totient_mul_eq_of_agreeing_primes {a b t : ℕ}
    (hTotient : a.totient = b.totient)
    (hSupport : ∀ p : ℕ, p.Prime → p ∣ t → (p ∣ a ↔ p ∣ b)) :
    (a * t).totient = (b * t).totient := by
  induction t using induction_on_primes with
  | zero => simp
  | one => simpa using hTotient
  | prime_mul p t hp ih =>
    have hScaled := ih fun q hq hqt => hSupport q hq (Nat.dvd_mul_left_of_dvd hqt p)
    have hpd : p ∣ a * t ↔ p ∣ b * t := by
      simp only [hp.dvd_mul, hSupport p hp (Nat.dvd_mul_right p t)]
    rw [mul_left_comm a p t, mul_left_comm b p t]
    by_cases hpa : p ∣ a * t
    · rw [Nat.totient_mul_of_prime_of_dvd hp hpa,
        Nat.totient_mul_of_prime_of_dvd hp (hpd.mp hpa), hScaled]
    · rw [Nat.totient_mul_of_prime_of_not_dvd hp hpa,
        Nat.totient_mul_of_prime_of_not_dvd hp (fun hpb => hpa (hpd.mpr hpb)), hScaled]

private theorem nearby_of_scaled_pair {a b t : ℕ} (ht : 0 < t) (hb : 0 < b)
    (hEven : 2 ∣ b) (hne : b ≠ a) (hTotient : (b * t).totient = (a * t).totient)
    (hLower : 2 * a ≤ 3 * b) (hUpper : 2 * b ≤ 3 * a) :
    HasNearbyEvenMate (a * t) := by
  refine ⟨b * t, Nat.mul_pos hb ht, ?_, ?_, hTotient, ?_, ?_⟩
  · exact fun heq => hne (Nat.eq_of_mul_eq_mul_right ht heq)
  · exact even_iff_two_dvd.mpr (Nat.dvd_mul_right_of_dvd hEven t)
  · simpa only [mul_assoc] using Nat.mul_le_mul_right t hLower
  · simpa only [mul_assoc] using Nat.mul_le_mul_right t hUpper

private theorem nearby_of_prime_once {x q : ℕ} (hx : 0 < x) (hp : q.Prime)
    (hThree : 3 ≤ q) (hqd : q ∣ x) (hSquare : ¬ q ^ 2 ∣ x) (hPred : q - 1 ∣ x) :
    HasNearbyEvenMate x := by
  obtain ⟨t, rfl⟩ := hqd
  have hqt : ¬ q ∣ t := by
    intro h
    apply hSquare
    simpa only [pow_two] using Nat.mul_dvd_mul_left q h
  have hPredPos : 0 < q - 1 := by omega
  have hCoprime : q.Coprime (q - 1) :=
    hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hPredPos (by omega))
  have hPredDvd := hCoprime.symm.dvd_of_dvd_mul_left hPred
  have hEven : 2 ∣ q - 1 := even_iff_two_dvd.mp (hp.even_sub_one (by omega))
  apply nearby_of_scaled_pair (b := q - 1) (Nat.pos_of_mul_pos_left hx) hPredPos hEven
  · omega
  · rw [totient_mul_of_prime_support (fun _ _ h => dvd_trans h hPredDvd),
      Nat.totient_mul_of_prime_of_not_dvd hp hqt]
  · omega
  · omega

private theorem cofactor_coprime {x a t p d : ℕ} (hp : p.Prime)
    (hEq : x = a * t) (hNotDvd : ¬ d ∣ x) (hDvd : d ∣ a * p) :
    p.Coprime t := by
  apply hp.coprime_iff_not_dvd.mpr
  intro hpt
  exact hNotDvd (hEq.symm ▸ dvd_trans hDvd (Nat.mul_dvd_mul_left a hpt))

/-- The two divisibilities certify that any difference in prime support of the
fixed blocks is confined to the new prime and the removed prime factors. -/
private theorem nearby_from_row {x a b q removed : ℕ} (hx : 0 < x)
    (ha : a ∣ x) (hSquare : ¬ q ^ 2 ∣ x) (hp : q.Prime)
    (hRemoved : ∀ t : ℕ, x = a * t → removed.Coprime t)
    (hTotient : a.totient = b.totient)
    (hThree : 3 ≤ q) (hPred : q - 1 ∣ a)
    (hb : 0 < b) (hEven : 2 ∣ b) (hne : b ≠ a)
    (hLower : 2 * a ≤ 3 * b) (hUpper : 2 * b ≤ 3 * a)
    (hLeft : a ∣ (b * (q * removed)) ^ 3) (hRight : b ∣ (a * (q * removed)) ^ 3) :
    HasNearbyEvenMate x := by
  by_cases hqd : q ∣ x
  · exact nearby_of_prime_once hx hp hThree hqd hSquare (dvd_trans hPred ha)
  obtain ⟨t, rfl⟩ := ha
  have ht : 0 < t := Nat.pos_of_mul_pos_left hx
  have hqCoprime := hp.coprime_iff_not_dvd.mpr
    (fun hqt : q ∣ t => hqd (Nat.dvd_mul_left_of_dvd hqt a))
  have hCoprime : (q * removed).Coprime t := hqCoprime.mul_left (hRemoved t rfl)
  have hSupport (p : ℕ) (hp : p.Prime) (hpt : p ∣ t) : p ∣ a ↔ p ∣ b := by
    have hExcluded : ¬ p ∣ q * removed := by
      intro h
      have hGcd := Nat.dvd_gcd h hpt
      change (q * removed).gcd t = 1 at hCoprime
      rw [hCoprime] at hGcd
      exact hp.not_dvd_one hGcd
    constructor
    · intro h
      exact (hp.dvd_mul.mp (hp.dvd_of_dvd_pow (dvd_trans h hLeft))).resolve_right hExcluded
    · intro h
      exact (hp.dvd_mul.mp (hp.dvd_of_dvd_pow (dvd_trans h hRight))).resolve_right hExcluded
  exact nearby_of_scaled_pair ht hb hEven hne
    (totient_mul_eq_of_agreeing_primes hTotient hSupport).symm hLower hUpper

private theorem totient_seven_cube : (343 : ℕ).totient = 294 := by
  exact Nat.totient_prime_pow_succ (by decide : Nat.Prime 7) 2

private theorem totient_36_mul_49 : (36 * 49 : ℕ).totient = 504 := by
  rw [Nat.totient_mul (by decide : Nat.Coprime 36 49)]
  decide

private theorem totient_108_mul_343 : (108 * 343 : ℕ).totient = 10584 := by
  rw [Nat.totient_mul (by decide : Nat.Coprime 108 343), totient_seven_cube]
  decide

set_option maxRecDepth 4096 in
/-- The explicit replacements give an even mate within a factor of 3/2. -/
theorem nearby_totient_mate {x : ℕ} (hx : 0 < x) (h4 : 4 ∣ x)
    (h3557 : ¬ 3557 ^ 2 ∣ x) (h3823 : ¬ 3823 ^ 2 ∣ x) (h37339 : ¬ 37339 ^ 2 ∣ x) :
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ Even y ∧ y.totient = x.totient ∧
      2 * x ≤ 3 * y ∧ 2 * y ≤ 3 * x := by
  change HasNearbyEvenMate x
  by_cases h9 : ¬ (9 : ℕ) ∣ x
  · apply nearby_from_row (a := 4) (b := 6) (q := 3) (removed := 1)
      hx h4 h9 (by decide) (fun t _ => Nat.coprime_one_left t) <;> decide
  have h36 : (36 : ℕ) ∣ x :=
    (by decide : Nat.Coprime 4 9).mul_dvd_of_dvd_of_dvd h4 (of_not_not h9)
  by_cases h49 : ¬ (49 : ℕ) ∣ x
  · apply nearby_from_row (b := 42) (q := 7) (removed := 1)
      hx h36 h49 (by decide) (fun t _ => Nat.coprime_one_left t) <;> decide
  have prime127 : Nat.Prime 127 := by decide
  by_cases h343 : ¬ (343 : ℕ) ∣ x
  · have hBase : (36 * 49 : ℕ) ∣ x :=
      (by decide : Nat.Coprime 36 49).mul_dvd_of_dvd_of_dvd h36 (of_not_not h49)
    by_cases h127 : ¬ (127 : ℕ) ^ 2 ∣ x
    · apply nearby_from_row (b := 12 * 127) (q := 127) (removed := 7)
        hx hBase h127 prime127 (fun _ heq => cofactor_coprime
          (by decide : Nat.Prime 7) heq h343 (by decide))
      · rw [totient_36_mul_49, Nat.totient_mul (by decide : Nat.Coprime 12 127),
          Nat.totient_prime prime127]
        decide
      all_goals decide
    have hLargeBase : (36 * 49 * 127 ^ 2 : ℕ) ∣ x :=
      (by decide : Nat.Coprime (36 * 49) (127 ^ 2)).mul_dvd_of_dvd_of_dvd
        hBase (of_not_not h127)
    have hPrime : Nat.Prime 3557 :=
      prime_of_trialInterval (k := 5) (by decide) (by decide) (by decide) (by decide)
    apply nearby_from_row (b := 54 * 127 * 3557) (removed := 7)
      hx hLargeBase h3557 hPrime (fun _ heq => cofactor_coprime
        (by decide : Nat.Prime 7) heq h343 (by decide))
    · rw [Nat.totient_mul (by decide : Nat.Coprime (36 * 49) (127 ^ 2)),
        totient_36_mul_49, Nat.totient_prime_pow_succ prime127 1,
        Nat.totient_mul (by decide : Nat.Coprime (54 * 127) 3557),
        Nat.totient_mul (by decide : Nat.Coprime 54 127),
        Nat.totient_prime prime127, Nat.totient_prime hPrime]
      decide
    all_goals decide
  have h343Dvd : (343 : ℕ) ∣ x := of_not_not h343
  by_cases h27 : ¬ (27 : ℕ) ∣ x
  · have prime13 : Nat.Prime 13 := by decide
    have hBase : (36 * 343 : ℕ) ∣ x :=
      (by decide : Nat.Coprime 36 343).mul_dvd_of_dvd_of_dvd h36 h343Dvd
    by_cases h13 : ¬ (13 : ℕ) ^ 2 ∣ x
    · apply nearby_from_row (b := 26 * 343) (q := 13) (removed := 3)
        hx hBase h13 prime13 (fun _ heq => cofactor_coprime
          (by decide : Nat.Prime 3) heq h27 (by decide))
      · rw [Nat.totient_mul (by decide : Nat.Coprime 36 343),
          Nat.totient_mul (by decide : Nat.Coprime 26 343), totient_seven_cube]
        decide
      all_goals decide
    have hLargeBase : (36 * 343 * 13 ^ 2 : ℕ) ∣ x :=
      (by decide : Nat.Coprime (36 * 343) (13 ^ 2)).mul_dvd_of_dvd_of_dvd
        hBase (of_not_not h13)
    have hPrime : Nat.Prime 3823 :=
      prime_of_trialInterval (k := 5) (by decide) (by decide) (by decide) (by decide)
    apply nearby_from_row (b := 42 * 13 * 3823) (removed := 1) hx hLargeBase h3823 hPrime
      (fun t _ => Nat.coprime_one_left t)
    · rw [Nat.totient_mul (by decide : Nat.Coprime (36 * 343) (13 ^ 2)),
        Nat.totient_mul (by decide : Nat.Coprime 36 343),
        totient_seven_cube, Nat.totient_prime_pow_succ prime13 1,
        Nat.totient_mul (by decide : Nat.Coprime (42 * 13) 3823),
        Nat.totient_mul (by decide : Nat.Coprime 42 13),
        Nat.totient_prime prime13, Nat.totient_prime hPrime]
      decide
    all_goals decide
  have h108 : (108 : ℕ) ∣ x :=
    (by decide : Nat.Coprime 4 27).mul_dvd_of_dvd_of_dvd h4 (of_not_not h27)
  have hBase : (108 * 343 : ℕ) ∣ x :=
    (by decide : Nat.Coprime 108 343).mul_dvd_of_dvd_of_dvd h108 h343Dvd
  by_cases h127 : ¬ (127 : ℕ) ^ 2 ∣ x
  · apply nearby_from_row (b := 6 * 49 * 127) (q := 127) (removed := 1)
      hx hBase h127 prime127 (fun t _ => Nat.coprime_one_left t)
    · rw [totient_108_mul_343, Nat.totient_mul (by decide : Nat.Coprime (6 * 49) 127),
        Nat.totient_mul (by decide : Nat.Coprime 6 49), Nat.totient_prime prime127]
      decide
    all_goals decide
  have hLargeBase : (108 * 343 * 127 ^ 2 : ℕ) ∣ x :=
    (by decide : Nat.Coprime (108 * 343) (127 ^ 2)).mul_dvd_of_dvd_of_dvd
      hBase (of_not_not h127)
  have hPrime : Nat.Prime 37339 :=
    prime_of_trialInterval (k := 7) (by decide) (by decide) (by decide) (by decide)
  apply nearby_from_row (b := 126 * 127 * 37339) (removed := 1) hx hLargeBase h37339 hPrime
    (fun t _ => Nat.coprime_one_left t)
  · rw [Nat.totient_mul (by decide : Nat.Coprime (108 * 343) (127 ^ 2)),
      totient_108_mul_343, Nat.totient_prime_pow_succ prime127 1,
      Nat.totient_mul (by decide : Nat.Coprime (126 * 127) 37339),
      Nat.totient_mul (by decide : Nat.Coprime 126 127),
      Nat.totient_prime prime127, Nat.totient_prime hPrime]
    decide
  all_goals decide

end Carmichael

#print axioms Carmichael.nearby_totient_mate
