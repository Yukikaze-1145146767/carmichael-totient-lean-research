import CTC.UniversalTotientMultiplier

namespace Carmichael

private theorem minimal_counterexample_divisor {y : ℕ} (hy : Counterexample y) :
    ∃ z : ℕ, Counterexample z ∧ z ∣ y ∧
      ∀ k : ℕ, Counterexample k → k ∣ y → z ≤ k := by
  classical
  let P : ℕ → Prop := fun z => Counterexample z ∧ z ∣ y
  have hP : ∃ z, P z := ⟨y, hy, dvd_refl y⟩
  let z := Nat.find hP
  have hz : P z := Nat.find_spec hP
  refine ⟨z, hz.1, hz.2, ?_⟩
  intro k hk hky
  exact Nat.find_min' hP ⟨hk, hky⟩

private theorem minimal_divisor_totient_support {y z : ℕ}
    (hz : Counterexample z) (hzy : z ∣ y)
    (hmin : ∀ k : ℕ, Counterexample k → k ∣ y → z ≤ k) :
    PrimeSupportLE z.totient z := by
  intro q hq hqφ
  by_contra hqz
  obtain ⟨d, a, hza, hda, hd, ha⟩ :=
    exists_coprime_split_totient_avoid hq hz.1 hqz
  have hdpos : 0 < d := by
    have hprod : 0 < d * a := hza ▸ hz.1
    exact Nat.pos_of_mul_pos_right hprod
  have hpred : ∀ p : ℕ, p.Prime → p ∣ d → ¬ p - 1 ∣ a.totient := by
    intro p hp hpd hdiv
    exact ha (dvd_trans (hd p hp hpd) hdiv)
  have hN : Counterexample (d * a) := by
    rw [← hza]
    exact hz
  have hac : Counterexample a :=
    hN.descend_mul_of_coprime_of_prime_pred_not_dvd hdpos hda hpred
  have hay : a ∣ y := by
    apply dvd_trans (show a ∣ z by
      refine ⟨d, ?_⟩
      rw [hza]
      ring) hzy
  have hdne : d ≠ 1 := by
    intro hd1
    exact ha (by simpa [hza, hd1] using hqφ)
  have hdone : 1 < d := by omega
  have halt : a < z := by
    rw [hza]
    simpa using Nat.mul_lt_mul_of_pos_right hdone hac.1
  exact (not_le_of_gt halt) (hmin a hac hay)

private theorem Counterexample.totient_support_reverse {z : ℕ}
    (hz : Counterexample z) (hs : PrimeSupportLE z.totient z) :
    PrimeSupportLE z z.totient := by
  intro q hq hqz
  have hqφ : q - 1 ∣ z.totient := by
    rw [← Nat.totient_prime hq]
    exact Nat.totient_dvd_of_dvd hqz
  have hpred : PrimeSupportLE (q - 1) z := by
    intro r hr hqr
    exact hs r hr (dvd_trans hqr hqφ)
  have hsq := hz.prime_sq_dvd hq hqz hpred
  apply dvd_trans (show q ∣ (q ^ 2).totient by
    rw [Nat.totient_prime_pow_succ hq 1, pow_one]
    exact dvd_mul_right _ _) (Nat.totient_dvd_of_dvd hsq)

private theorem totient_ratio_le_of_prime_support {z n : ℕ}
    (hn : 0 < n) (hs : PrimeSupportLE z n) :
    z * n.totient ≤ n * z.totient := by
  classical
  let S := z.primeFactors
  let T := n.primeFactors
  let R := T \ S
  have hsub : S ⊆ T := by
    intro q hqS
    change q ∈ z.primeFactors at hqS
    change q ∈ n.primeFactors
    have hq := Nat.prime_of_mem_primeFactors hqS
    exact hq.mem_primeFactors (hs q hq (Nat.dvd_of_mem_primeFactors hqS)) hn.ne'
  have hprod : (∏ p ∈ R, p) * (∏ p ∈ S, p) = ∏ p ∈ T, p := by
    simpa [R] using (Finset.prod_sdiff hsub :
      (∏ p ∈ T \ S, p) * (∏ p ∈ S, p) = ∏ p ∈ T, p)
  have hprodPred : (∏ p ∈ R, (p - 1)) * (∏ p ∈ S, (p - 1)) =
      ∏ p ∈ T, (p - 1) := by
    simpa [R] using (Finset.prod_sdiff (f := fun p : ℕ => p - 1) hsub :
      (∏ p ∈ T \ S, (p - 1)) * (∏ p ∈ S, (p - 1)) =
        ∏ p ∈ T, (p - 1))
  have hRle : (∏ p ∈ R, (p - 1)) ≤ ∏ p ∈ R, p := by
    apply Finset.prod_le_prod
    intro p hp
    exact Nat.sub_le _ _
  have hSpos : 0 < ∏ p ∈ S, p := by
    apply Finset.prod_pos
    intro p hp
    change p ∈ z.primeFactors at hp
    exact (Nat.prime_of_mem_primeFactors hp).pos
  have hRpos : 0 < ∏ p ∈ R, p := by
    apply Finset.prod_pos
    intro p hp
    have hpT : p ∈ T := (Finset.mem_sdiff.mp hp).1
    change p ∈ n.primeFactors at hpT
    exact (Nat.prime_of_mem_primeFactors hpT).pos
  have hZ : z.totient * (∏ p ∈ S, p) =
      z * ∏ p ∈ S, (p - 1) := by
    simpa [S] using Nat.totient_mul_prod_primeFactors z
  have hN : n.totient * (∏ p ∈ T, p) =
      n * ∏ p ∈ T, (p - 1) := by
    simpa [T] using Nat.totient_mul_prod_primeFactors n
  have hmul :
      (z * n.totient) * ((∏ p ∈ R, p) * (∏ p ∈ S, p)) ≤
        (n * z.totient) * ((∏ p ∈ R, p) * (∏ p ∈ S, p)) := by
    calc
      (z * n.totient) * ((∏ p ∈ R, p) * (∏ p ∈ S, p)) =
          z * (n.totient * (∏ p ∈ T, p)) := by rw [hprod]; ring
      _ = z * (n * ∏ p ∈ T, (p - 1)) := by rw [hN]
      _ = (z * n) * ((∏ p ∈ R, (p - 1)) * (∏ p ∈ S, (p - 1))) := by
        rw [← hprodPred]
        ring
      _ = (z * n * (∏ p ∈ S, (p - 1))) * (∏ p ∈ R, (p - 1)) := by ring
      _ ≤ (z * n * (∏ p ∈ S, (p - 1))) * (∏ p ∈ R, p) :=
        Nat.mul_le_mul_left _ hRle
      _ = n * (z.totient * (∏ p ∈ S, p)) * (∏ p ∈ R, p) := by
        rw [hZ]
        ring
      _ = (n * z.totient) * ((∏ p ∈ R, p) * (∏ p ∈ S, p)) := by ring
  exact le_of_mul_le_mul_right hmul (Nat.mul_pos hRpos hSpos)

/-- A smaller totient with no new prime support cannot be a singleton fibre. -/
theorem LeastCounterexample.hasMate_of_smaller_totient {n y : ℕ}
    (hn : LeastCounterexample n) (hy : 0 < y)
    (hyt : y.totient < n.totient)
    (hys : PrimeSupportLE y.totient n) : HasMate y := by
  by_contra hno
  have hyc : Counterexample y := ⟨hy, hno⟩
  obtain ⟨z, hz, hzy, hmin⟩ := minimal_counterexample_divisor hyc
  have hzs := minimal_divisor_totient_support hz hzy hmin
  have hzs' := hz.totient_support_reverse hzs
  have hzφ : z.totient ∣ y.totient := Nat.totient_dvd_of_dvd hzy
  have hzns : PrimeSupportLE z n := by
    intro q hq hqz
    exact hys q hq (dvd_trans (hzs' q hq hqz) hzφ)
  have hratio := totient_ratio_le_of_prime_support hn.1.1 hzns
  have hzφle : z.totient ≤ y.totient :=
    Nat.le_of_dvd (Nat.totient_pos.mpr hy) hzφ
  have hzφlt : z.totient < n.totient := lt_of_le_of_lt hzφle hyt
  have hmul_lt : z * n.totient < n * n.totient :=
    hratio.trans_lt (Nat.mul_lt_mul_of_pos_left hzφlt hn.1.1)
  have hzn : z < n := by
    by_contra h
    have hnz : n ≤ z := Nat.le_of_not_gt h
    exact (not_lt_of_ge (Nat.mul_le_mul_right n.totient hnz)) hmul_lt
  exact (not_le_of_gt hzn) (hn.2 z hz)

/-- A proper positive divisor of `φ n` has a mate, without assuming `y < n`. -/
theorem LeastCounterexample.hasMate_of_totient_proper_divisor {n y : ℕ}
    (hn : LeastCounterexample n) (hy : 0 < y)
    (hdiv : y.totient ∣ n.totient) (hne : y.totient ≠ n.totient) :
    HasMate y := by
  have hφn : 0 < n.totient := Nat.totient_pos.mpr hn.1.1
  have hyt : y.totient < n.totient :=
    lt_of_le_of_ne (Nat.le_of_dvd hφn hdiv) hne
  have hys : PrimeSupportLE y.totient n := by
    intro q hq hqy
    exact hn.totient_support q hq (dvd_trans hqy hdiv)
  exact hn.hasMate_of_smaller_totient hy hyt hys

/-- The minimal counterexample divisor gives the singleton-fibre product bound. -/
private theorem single_fiber_witness_data {n y m : ℕ}
    (hn : LeastCounterexample n) (hy : 0 < y)
    (hm : y.totient = m) (hno : ¬ HasMate y) :
    ∃ z : ℕ, Counterexample z ∧ z ∣ y ∧ n ≤ z ∧
      z.totient ∣ m ∧ z * m.totient ≤ m * z.totient := by
  have hyc : Counterexample y := ⟨hy, hno⟩
  obtain ⟨z, hz, hzy, hmin⟩ := minimal_counterexample_divisor hyc
  have hzs := minimal_divisor_totient_support hz hzy hmin
  have hzs' := hz.totient_support_reverse hzs
  have hzφ : z.totient ∣ y.totient := Nat.totient_dvd_of_dvd hzy
  have hmpos : 0 < m := by
    rw [← hm]
    exact Nat.totient_pos.mpr hy
  have hzms : PrimeSupportLE z m := by
    intro q hq hqz
    have hqφ : q ∣ y.totient := dvd_trans (hzs' q hq hqz) hzφ
    simpa [hm] using hqφ
  have hratio := totient_ratio_le_of_prime_support hmpos hzms
  exact ⟨z, hz, hzy, hn.2 z hz, by simpa [hm] using hzφ, hratio⟩

/-- The minimal counterexample divisor gives the singleton-fibre product bound. -/
theorem LeastCounterexample.single_fiber_witness_bound {n y m : ℕ}
    (hn : LeastCounterexample n) (hy : 0 < y)
    (hm : y.totient = m) (hno : ¬ HasMate y) :
    ∃ z : ℕ, Counterexample z ∧ z ∣ y ∧ n ≤ z ∧
      z * m.totient ≤ m * m := by
  obtain ⟨z, hz, hzy, hnz, hzφ, hratio⟩ :=
    single_fiber_witness_data hn hy hm hno
  have hmpos : 0 < m := by
    rw [← hm]
    exact Nat.totient_pos.mpr hy
  have hzφle : z.totient ≤ m := Nat.le_of_dvd hmpos hzφ
  have hbound : z * m.totient ≤ m * m :=
    hratio.trans (Nat.mul_le_mul_left m hzφle)
  exact ⟨z, hz, hzy, hnz, hbound⟩

/-- Natural-number form of the singleton totient-fibre bound. -/
theorem LeastCounterexample.single_fiber_product_bound {n y m : ℕ}
    (hn : LeastCounterexample n) (hy : 0 < y)
    (hm : y.totient = m) (hno : ¬ HasMate y) :
    n * m.totient ≤ m * m := by
  obtain ⟨z, _, _, hnz, hzbound⟩ :=
    hn.single_fiber_witness_bound hy hm hno
  exact (Nat.mul_le_mul_right m.totient hnz).trans hzbound

/-- For a least counterexample, `n` and `φ n` have the same prime support. -/
theorem LeastCounterexample.self_totient_product_eq {n : ℕ}
    (hn : LeastCounterexample n) :
    n * (n.totient).totient = n.totient * n.totient := by
  have hnφs : PrimeSupportLE n n.totient := by
    intro q hq hqn
    have hsq := hn.prime_square_dvd hq hqn
    apply dvd_trans (show q ∣ (q ^ 2).totient by
      rw [Nat.totient_prime_pow_succ hq 1, pow_one]
      exact dvd_mul_right _ _) (Nat.totient_dvd_of_dvd hsq)
  have hleft := totient_ratio_le_of_prime_support
    (z := n) (n := n.totient) (Nat.totient_pos.mpr hn.1.1) hnφs
  have hright := totient_ratio_le_of_prime_support
    (z := n.totient) (n := n) hn.1.1 hn.totient_support
  exact Nat.le_antisymm hleft hright

/-- Equality in the singleton-fibre product bound occurs exactly at `m = φ n`. -/
theorem LeastCounterexample.single_fiber_product_eq_iff {n y m : ℕ}
    (hn : LeastCounterexample n) (hy : 0 < y)
    (hm : y.totient = m) (hno : ¬ HasMate y) :
    n * m.totient = m * m ↔ m = n.totient := by
  constructor
  · intro heq
    obtain ⟨z, hz, hzy, hnz, hzφ, hratio⟩ :=
      single_fiber_witness_data hn hy hm hno
    have hmpos : 0 < m := by
      rw [← hm]
      exact Nat.totient_pos.mpr hy
    have hmφpos : 0 < m.totient := Nat.totient_pos.mpr hmpos
    have hleft : n * m.totient ≤ z * m.totient :=
      Nat.mul_le_mul_right m.totient hnz
    have hz_eq : z * m.totient = n * m.totient := by
      apply Nat.le_antisymm
      · calc
          z * m.totient ≤ m * z.totient := hratio
          _ ≤ m * m := Nat.mul_le_mul_left m (Nat.le_of_dvd hmpos hzφ)
          _ = n * m.totient := heq.symm
      · exact hleft
    have hzn : z = n := Nat.eq_of_mul_eq_mul_right hmφpos hz_eq
    have hm_le_zφ : m ≤ z.totient := by
      apply Nat.le_of_mul_le_mul_left _ hmpos
      calc
        m * m = n * m.totient := heq.symm
        _ = z * m.totient := by rw [hzn]
        _ ≤ m * z.totient := hratio
    have hm_eq_zφ : m = z.totient :=
      Nat.le_antisymm hm_le_zφ (Nat.le_of_dvd hmpos hzφ)
    calc
      m = z.totient := hm_eq_zφ
      _ = n.totient := by rw [hzn]
  · intro hm_n
    rw [hm_n]
    exact hn.self_totient_product_eq

end Carmichael

#print axioms Carmichael.LeastCounterexample.hasMate_of_smaller_totient
#print axioms Carmichael.LeastCounterexample.hasMate_of_totient_proper_divisor
#print axioms Carmichael.LeastCounterexample.single_fiber_witness_bound
#print axioms Carmichael.LeastCounterexample.single_fiber_product_bound
#print axioms Carmichael.LeastCounterexample.single_fiber_product_eq_iff
#print axioms Carmichael.LeastCounterexample.self_totient_product_eq
