import CTC.Basic

namespace Carmichael

def supportRadical (s : Finset ℕ) : ℕ := ∏ p ∈ s, p

def supportPredecessorProduct (s : Finset ℕ) : ℕ := ∏ p ∈ s, (p - 1)

def AdmissibleSupport (m : ℕ) (s : Finset ℕ) : Prop :=
  (∀ p ∈ s, Nat.Prime p) ∧ supportPredecessorProduct s ∣ m ∧
    (m / supportPredecessorProduct s).primeFactors ⊆ s

instance (m : ℕ) (s : Finset ℕ) : Decidable (AdmissibleSupport m s) :=
  inferInstanceAs (Decidable ((∀ p ∈ s, Nat.Prime p) ∧
    supportPredecessorProduct s ∣ m ∧
    (m / supportPredecessorProduct s).primeFactors ⊆ s))

def supportWitness (m : ℕ) (s : Finset ℕ) : ℕ :=
  supportRadical s * (m / supportPredecessorProduct s)

theorem supportRadical_pos {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) :
    0 < supportRadical s :=
  Finset.prod_pos fun p hp => (hs p hp).pos

theorem supportPredecessorProduct_pos {s : Finset ℕ}
    (hs : ∀ p ∈ s, Nat.Prime p) : 0 < supportPredecessorProduct s := by
  apply Finset.prod_pos
  intro p hp
  have := (hs p hp).two_le
  omega

theorem primeFactors_supportRadical {s : Finset ℕ}
    (hs : ∀ p ∈ s, Nat.Prime p) : (supportRadical s).primeFactors = s := by
  induction s using Finset.induction_on with
  | empty => simp [supportRadical]
  | @insert p s hps ih =>
      have hp := hs p (Finset.mem_insert_self p s)
      have hsp : ∀ q ∈ s, Nat.Prime q := fun q hq => hs q (Finset.mem_insert_of_mem hq)
      have hprod : supportRadical (insert p s) = p * supportRadical s := by
        simp [supportRadical, hps]
      rw [hprod, Nat.primeFactors_mul hp.ne_zero (supportRadical_pos hsp).ne', ih hsp]
      simp [hp.primeFactors]

theorem admissibleSupport_primeFactors {n : ℕ} (hn : 0 < n) :
    AdmissibleSupport n.totient n.primeFactors := by
  have hs : ∀ p ∈ n.primeFactors, Nat.Prime p := fun _ hp => Nat.prime_of_mem_primeFactors hp
  have hdpos := supportPredecessorProduct_pos hs
  have hphi : n.totient = (n / supportRadical n.primeFactors) *
      supportPredecessorProduct n.primeFactors := Nat.totient_eq_div_primeFactors_mul n
  have hquot : n.totient / supportPredecessorProduct n.primeFactors =
      n / supportRadical n.primeFactors := by
    rw [hphi, Nat.mul_div_cancel _ hdpos]
  refine ⟨hs, ?_, ?_⟩
  · rw [hphi]
    exact dvd_mul_left _ _
  · rw [hquot]
    intro p hp
    exact (Nat.prime_of_mem_primeFactors hp).mem_primeFactors
      (dvd_trans (Nat.dvd_of_mem_primeFactors hp)
        (Nat.div_dvd_of_dvd (Nat.prod_primeFactors_dvd n))) hn.ne'

theorem supportWitness_primeFactors {n : ℕ} (_hn : 0 < n) :
    supportWitness n.totient n.primeFactors = n := by
  have hs : ∀ p ∈ n.primeFactors, Nat.Prime p := fun _ hp => Nat.prime_of_mem_primeFactors hp
  have hdpos := supportPredecessorProduct_pos hs
  have hphi : n.totient = (n / supportRadical n.primeFactors) *
      supportPredecessorProduct n.primeFactors := Nat.totient_eq_div_primeFactors_mul n
  unfold supportWitness
  rw [hphi, Nat.mul_div_cancel _ hdpos]
  exact Nat.mul_div_cancel' (Nat.prod_primeFactors_dvd n)

theorem supportWitness_spec {m : ℕ} {s : Finset ℕ} (hm : 0 < m)
    (hs : AdmissibleSupport m s) :
    0 < supportWitness m s ∧ (supportWitness m s).primeFactors = s ∧
      (supportWitness m s).totient = m := by
  have hrpos := supportRadical_pos hs.1
  have hdpos := supportPredecessorProduct_pos hs.1
  have htpos : 0 < m / supportPredecessorProduct s :=
    Nat.div_pos (Nat.le_of_dvd hm hs.2.1) hdpos
  have hr := primeFactors_supportRadical hs.1
  have hsupport : (supportWitness m s).primeFactors = s := by
    unfold supportWitness
    rw [Nat.primeFactors_mul hrpos.ne' htpos.ne', hr]
    exact Finset.union_eq_left.mpr hs.2.2
  refine ⟨Nat.mul_pos hrpos htpos, hsupport, ?_⟩
  have hphi : (supportWitness m s).totient * supportRadical s =
      supportWitness m s * supportPredecessorProduct s := by
    simpa only [hsupport, supportRadical, supportPredecessorProduct] using
      Nat.totient_mul_prod_primeFactors (supportWitness m s)
  apply Nat.eq_of_mul_eq_mul_left hrpos
  calc
    supportRadical s * (supportWitness m s).totient =
        (supportWitness m s).totient * supportRadical s := Nat.mul_comm _ _
    _ = supportWitness m s * supportPredecessorProduct s := hphi
    _ = supportRadical s * m := by
      unfold supportWitness
      rw [Nat.mul_assoc, Nat.div_mul_cancel hs.2.1]

/-- 支持集和 totient 的值共同唯一确定正整数原像。 -/
theorem eq_of_totient_eq_primeFactors_eq {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hphi : a.totient = b.totient) (hs : a.primeFactors = b.primeFactors) : a = b := by
  calc
    a = supportWitness a.totient a.primeFactors := (supportWitness_primeFactors ha).symm
    _ = supportWitness b.totient b.primeFactors := by rw [hphi, hs]
    _ = b := supportWitness_primeFactors hb

def totientCandidatePrimes (m : ℕ) : Finset ℕ :=
  (Finset.range (m + 2)).filter fun p => p.Prime ∧ p - 1 ∣ m

def inverseTotientSupports (m : ℕ) : Finset (Finset ℕ) :=
  (totientCandidatePrimes m).powerset.filter (AdmissibleSupport m)

def inverseTotient (m : ℕ) : Finset ℕ :=
  (inverseTotientSupports m).image (supportWitness m)

theorem admissibleSupport_subset_candidates {m : ℕ} {s : Finset ℕ}
    (hm : 0 < m) (hs : AdmissibleSupport m s) : s ⊆ totientCandidatePrimes m := by
  intro p hp
  have hprime := hs.1 p hp
  have hpred : p - 1 ∣ m := dvd_trans
    (Finset.dvd_prod_of_mem (fun q : ℕ => q - 1) hp) hs.2.1
  have hle := Nat.le_of_dvd hm hpred
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_range.mpr (by omega), hprime, hpred⟩

theorem mem_inverseTotientSupports {m : ℕ} {s : Finset ℕ} (hm : 0 < m) :
    s ∈ inverseTotientSupports m ↔ AdmissibleSupport m s := by
  simp only [inverseTotientSupports, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨And.right, fun hs => ⟨admissibleSupport_subset_candidates hm hs, hs⟩⟩

/-- 对每个正整数目标值，有限搜索覆盖且仅覆盖全部正整数原像。 -/
theorem mem_inverseTotient {m n : ℕ} (hm : 0 < m) :
    n ∈ inverseTotient m ↔ 0 < n ∧ n.totient = m := by
  constructor
  · intro hn
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hn
    have h := supportWitness_spec hm ((mem_inverseTotientSupports hm).mp hs)
    exact ⟨h.1, h.2.2⟩
  · rintro ⟨hn, hphi⟩
    apply Finset.mem_image.mpr
    refine ⟨n.primeFactors, ?_, ?_⟩
    · apply (mem_inverseTotientSupports hm).mpr
      simpa only [hphi] using admissibleSupport_primeFactors hn
    · rw [← hphi]
      exact supportWitness_primeFactors hn

theorem hasMate_iff_admissibleSupport {n : ℕ} (hn : 0 < n) :
    HasMate n ↔ ∃ s : Finset ℕ,
      AdmissibleSupport n.totient s ∧ s ≠ n.primeFactors := by
  constructor
  · rintro ⟨k, hk, hkne, hphi⟩
    refine ⟨k.primeFactors, ?_, ?_⟩
    · simpa only [hphi] using admissibleSupport_primeFactors hk
    · intro hs
      exact hkne (eq_of_totient_eq_primeFactors_eq hk hn hphi hs)
  · rintro ⟨s, hs, hsne⟩
    obtain ⟨hwpos, hws, hwphi⟩ := supportWitness_spec (Nat.totient_pos.mpr hn) hs
    refine ⟨supportWitness n.totient s, hwpos, ?_, hwphi⟩
    intro heq
    exact hsne (hws.symm.trans (congrArg Nat.primeFactors heq))

theorem conjecture_iff_inverseTotient_card :
    Conjecture ↔ ∀ m : ℕ, 0 < m → (inverseTotient m).card ≠ 1 := by
  constructor
  · intro hc m hm hcard
    obtain ⟨n, hn⟩ := Finset.card_eq_one.mp hcard
    have hmem : n ∈ inverseTotient m := by rw [hn]; exact Finset.mem_singleton_self n
    obtain ⟨hnpos, hnphi⟩ := (mem_inverseTotient hm).mp hmem
    obtain ⟨k, hkpos, hkne, hkphi⟩ := hc n hnpos
    have hkmem := (mem_inverseTotient hm).mpr ⟨hkpos, hkphi.trans hnphi⟩
    rw [hn, Finset.mem_singleton] at hkmem
    exact hkne hkmem
  · intro h n hn
    by_contra hmate
    have hm : 0 < n.totient := Nat.totient_pos.mpr hn
    have hsingle : inverseTotient n.totient = {n} := by
      ext k
      rw [mem_inverseTotient hm, Finset.mem_singleton]
      constructor
      · rintro ⟨hk, hphi⟩
        by_contra hne
        exact hmate ⟨k, hk, hne, hphi⟩
      · rintro rfl
        exact ⟨hn, rfl⟩
    apply h n.totient hm
    rw [hsingle, Finset.card_singleton]

theorem inverseTotient_one : inverseTotient 1 = {1, 2} := by
  decide +kernel

theorem inverseTotient_twelve : inverseTotient 12 = {13, 21, 26, 28, 36, 42} := by
  decide +kernel

/-- 联合引入 29 和 127 的支持集证书。 -/
theorem joint_support_example : HasMate 12348 := by
  have hs : (12348 : ℕ).primeFactors = {2, 3, 7} := by decide +kernel
  have hphi : (12348 : ℕ).totient = 3528 := by
    have h := Nat.totient_eq_div_primeFactors_mul 12348
    norm_num [hs] at h
    exact h
  apply (hasMate_iff_admissibleSupport (by decide : 0 < (12348 : ℕ))).mpr
  refine ⟨{29, 127}, ?_, ?_⟩
  · rw [hphi]
    decide +kernel
  · rw [hs]
    decide

end Carmichael

#print axioms Carmichael.supportWitness_spec
#print axioms Carmichael.eq_of_totient_eq_primeFactors_eq
#print axioms Carmichael.mem_inverseTotient
#print axioms Carmichael.hasMate_iff_admissibleSupport
#print axioms Carmichael.conjecture_iff_inverseTotient_card
#print axioms Carmichael.inverseTotient_one
#print axioms Carmichael.inverseTotient_twelve
#print axioms Carmichael.joint_support_example
