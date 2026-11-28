import CTC.Propagation

namespace Carmichael

/-- 允许从保留的素数中调入系数 f；它仍不能改变标记的奇数部分。 -/
theorem exchange_marker_rigidity {d z L f : ℕ}
    (hd : Odd d) (hz : Odd z) (hsq : ∀ r : ℕ, r.Prime → r ∣ z → r ^ 2 ∣ z)
    (hclosed : PrimeSupportLE d.totient (2*d)) (hcop : L.Coprime z)
    (hfc : f.Coprime z) (h4 : ¬ 4 ∣ L) (hval : (2*f)*d.totient = L*z.totient) :
    d = z ∧ L = 2*f := by
  classical
  have hz0 : 0 < z := by by_contra! h; exact hz.not_two_dvd_nat (by simp [show z = 0 by omega])
  have hd0 : 0 < d := by by_contra! h; exact hd.not_two_dvd_nat (by simp [show d = 0 by omega])
  have hsub : z.primeFactors ⊆ d.primeFactors := by
    intro r hr
    obtain ⟨hp, hrz, _⟩ := Nat.mem_primeFactors.mp hr
    have hr2 : ¬ r ∣ 2 := by
      intro h
      have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
      exact hz.not_two_dvd_nat (he ▸ hrz)
    have hrf : r ∣ z.totient := by
      have h := Nat.totient_dvd_of_dvd (hsq r hp hrz)
      rw [show (r^2).totient = r*(r-1) by simpa using Nat.totient_prime_pow_succ hp 1] at h
      exact dvd_trans (dvd_mul_right r _) h
    have hrk : ¬ r ∣ 2*f := by
      intro h
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨r, hp, (hp.dvd_mul.mp h).resolve_left hr2, hrz⟩) hfc
    have hrd : r ∣ (2*f)*d.totient := hval ▸ dvd_mul_of_dvd_right hrf L
    exact hp.mem_primeFactors ((hp.dvd_mul.mp (hclosed r hp ((hp.dvd_mul.mp hrd).resolve_left hrk))).resolve_left hr2) hd0.ne'
  let S := d.primeFactors \ z.primeFactors
  let R := ∏ r ∈ S, r
  let P := ∏ r ∈ S, (r-1)
  let Z := ∏ r ∈ z.primeFactors, r
  let T := ∏ r ∈ z.primeFactors, (r-1)
  have hR : R*Z = ∏ r ∈ d.primeFactors, r := Finset.prod_sdiff hsub
  have hP : P*T = ∏ r ∈ d.primeFactors, (r-1) := Finset.prod_sdiff hsub
  have hT : 0 < T := Finset.prod_pos fun r hr => by have := (Nat.prime_of_mem_primeFactors hr).two_le; omega
  have hdz := Nat.totient_mul_prod_primeFactors d
  rw [← hR, ← hP] at hdz
  have hzz : z.totient*Z = z*T := Nat.totient_mul_prod_primeFactors z
  have heq : (2*f)*d*P = L*(R*z) := by
    apply Nat.eq_of_mul_eq_mul_right hT
    calc
      (2*f)*d*P*T = (2*f)*(d*(P*T)) := by ring
      _ = (2*f)*(d.totient*(R*Z)) := by rw [hdz]
      _ = ((2*f)*d.totient)*R*Z := by ring
      _ = L*R*(z.totient*Z) := by rw [hval]; ring
      _ = L*(R*z)*T := by rw [hzz]; ring
  have hempty : S = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro r hr
    have hrd := (Finset.mem_sdiff.mp hr).1
    have hp := Nat.prime_of_mem_primeFactors hrd
    have hrne : r ≠ 2 := fun he => hd.not_two_dvd_nat (he ▸ Nat.dvd_of_mem_primeFactors hrd)
    have hpred : 2 ∣ r-1 := by have := hp.eq_two_or_odd.resolve_left hrne; omega
    have h2P := dvd_trans hpred (Finset.dvd_prod_of_mem (fun r : ℕ => r-1) hr)
    obtain ⟨v, hv⟩ := h2P
    have h4all : 4 ∣ L*(R*z) := ⟨f*d*v, by rw [← heq, show P = 2*v from hv]; ring⟩
    have hRd := dvd_trans (show R ∣ ∏ r ∈ d.primeFactors, r from ⟨Z, hR.symm⟩) (Nat.prod_primeFactors_dvd d)
    have hRodd := Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => hd.not_two_dvd_nat (dvd_trans h hRd))
    have hzodd := Nat.prime_two.coprime_iff_not_dvd.mpr hz.not_two_dvd_nat
    exact h4 (((Nat.coprime_mul_iff_right.mpr ⟨hRodd, hzodd⟩).pow_left 2).dvd_of_dvd_mul_right h4all)
  have he : (2*f)*d = L*z := by simpa [P, R, hempty] using heq
  have hzc := Nat.coprime_mul_iff_right.mpr ⟨(Nat.prime_two.coprime_iff_not_dvd.mpr hz.not_two_dvd_nat).symm, hfc.symm⟩
  have hdvd : z ∣ d := hzc.dvd_of_dvd_mul_left
    (he ▸ dvd_mul_left z L)
  obtain ⟨m, hm⟩ := hdvd
  have hLm : L = (2*f)*m := Nat.eq_of_mul_eq_mul_right hz0 (he.symm.trans (by rw [hm]; ring))
  have hm1 : m = 1 := by
    by_contra hn
    obtain ⟨r, hp, hrm⟩ := Nat.exists_prime_and_dvd hn
    have hrd : r ∣ d := hm ▸ dvd_mul_of_dvd_right hrm z
    have hrz : r ∈ z.primeFactors := by
      by_contra h
      have hmem : r ∈ S := Finset.mem_sdiff.mpr ⟨hp.mem_primeFactors hrd hd0.ne', h⟩
      simp [hempty] at hmem
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨r, hp, hLm ▸ dvd_mul_of_dvd_right hrm (2*f),
      Nat.dvd_of_mem_primeFactors hrz⟩) hcop
  exact ⟨by simpa [hm1] using hm, by simpa [hm1] using hLm⟩

private theorem squarefull_unitary_left {a b : ℕ}
    (hs : ∀ r : ℕ, r.Prime → r ∣ a*b → r^2 ∣ a*b) (hc : a.Coprime b) :
    ∀ r : ℕ, r.Prime → r ∣ a → r^2 ∣ a := by
  intro r hr hra
  exact ((hc.coprime_dvd_left hra).pow_left 2).dvd_of_dvd_mul_right
    (hs r hr (dvd_mul_of_dvd_left hra b))

/-- 对 n=B(e t) 替换为 p(f t)，完全分类能命中闭合奇标记的块 B。 -/
theorem classify_marker_exchange {B e f t d p : ℕ}
    (h4 : 4 ∣ B*(e*t)) (h8 : ¬ 8 ∣ B*(e*t))
    (hsq : ∀ r : ℕ, r.Prime → r ∣ B*(e*t) → r^2 ∣ B*(e*t))
    (hc : B.Coprime (e*t)) (hse : PrimeSupportLE e t) (hsf : PrimeSupportLE f t)
    (hd : Odd d) (hclosed : PrimeSupportLE d.totient (2*d))
    (hmark : p = 1 + 2*d.totient) (hbal : (p-1)*f = e*B.totient) :
    (B = d ∧ e = 2*f) ∨ (B = 4*d ∧ e = f) := by
  have hbf : B.Coprime f := by
    by_contra h
    obtain ⟨r, hr, hrB, hrf⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨r, hr, hrB, dvd_mul_of_dvd_right (hsf r hr hrf) e⟩) hc
  have hbe := (Nat.coprime_mul_iff_right.mp hc).1
  have hb := squarefull_unitary_left hsq hc
  have hval : (2*f)*d.totient = e*B.totient := by
    rw [hmark, Nat.add_sub_cancel_left] at hbal
    calc
      _ = (2*d.totient)*f := by ring
      _ = _ := hbal
  by_cases h2 : 2 ∣ B
  · have htwo := hc.coprime_dvd_left h2
    have h4B := (htwo.pow_left 2).dvd_of_dvd_mul_right h4
    obtain ⟨z, hz⟩ := h4B
    have hodd : Odd z := by
      rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
      rintro ⟨s, h⟩
      exact h8 ⟨s*(e*t), by rw [hz, h]; ring⟩
    have h4z : Nat.Coprime 4 z :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr hodd.not_two_dvd_nat).pow_left 2
    have hzB : z ∣ B := hz ▸ dvd_mul_left z 4
    have hsz : ∀ r : ℕ, r.Prime → r ∣ z → r^2 ∣ z := by
      apply squarefull_unitary_left (b := 4) _ h4z.symm
      simpa [hz, Nat.mul_comm] using hb
    have h4L : ¬ 4 ∣ 2*e := by
      intro h
      have heven : 2 ∣ e := by omega
      exact (Nat.prime_two.coprime_iff_not_dvd.mp htwo) (dvd_mul_of_dvd_left heven t)
    have hfB : B.totient = 2*z.totient := by
      rw [hz, Nat.totient_mul h4z, show (4 : ℕ).totient = 2 by decide]
    have hr := exchange_marker_rigidity hd hodd hsz hclosed
      (Nat.coprime_mul_iff_left.mpr ⟨Nat.prime_two.coprime_iff_not_dvd.mpr hodd.not_two_dvd_nat,
        (hbe.coprime_dvd_left hzB).symm⟩)
      (hbf.coprime_dvd_left hzB).symm h4L
      (hval.trans (by rw [hfB]; ring))
    exact Or.inr ⟨by rw [hz, hr.1], by have := hr.2; omega⟩
  · have hodd : Odd B := by rwa [← Nat.not_even_iff_odd, even_iff_two_dvd]
    have h4e : ¬ 4 ∣ e := by
      intro h
      have h2t := hse 2 Nat.prime_two (dvd_trans (by decide : 2 ∣ 4) h)
      exact h8 (dvd_mul_of_dvd_right (Nat.mul_dvd_mul h h2t) B)
    obtain ⟨heq, he⟩ := exchange_marker_rigidity hd hodd hb hclosed hbe.symm hbf.symm h4e hval
    exact Or.inl ⟨heq.symm, he⟩

end Carmichael

#print axioms Carmichael.exchange_marker_rigidity
#print axioms Carmichael.classify_marker_exchange
