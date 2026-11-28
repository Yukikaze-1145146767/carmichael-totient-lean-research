import CTC.MinimalCounterexample

namespace Carmichael

private theorem layer_totient {p a : ℕ} (hp : p.Prime) (ha : p ∣ a) (s : ℕ) :
    (p ^ s * a).totient = p ^ s * a.totient :=
  totient_mul_of_prime_support fun q hq h => by
    have heq := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)
    simpa [heq] using ha

/-- 在含有 p 的较低层，任何不同的原像都必须避开 p。 -/
theorem Counterexample.lower_layer_unique {p a b s : ℕ}
    (hn : Counterexample (p ^ s * a)) (hp : p.Prime) (ha : p ∣ a)
    (hb : 0 < b) (hpb : p ∣ b) (hphi : b.totient = a.totient) : b = a := by
  apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos s)
  apply hn.unique (Nat.mul_pos (pow_pos hp.pos s) hb)
  rw [layer_totient hp hpb, layer_totient hp ha, hphi]

theorem LeastCounterexample.lower_layer_exists {p a s : ℕ}
    (hn : LeastCounterexample (p ^ s * a)) (hp : p.Prime) (ha : p ∣ a)
    (hs : 0 < s) : ∃ b : ℕ, 0 < b ∧ ¬ p ∣ b ∧ b.totient = a.totient := by
  have ha0 := Nat.pos_of_mul_pos_left hn.1.1
  have hpow : 1 < p ^ s := one_lt_pow' hp.one_lt hs.ne'
  have hlt : a < p ^ s * a := by simpa using Nat.mul_lt_mul_of_pos_right hpow ha0
  have hmate : HasMate a := by
    by_contra h
    exact (not_le_of_gt hlt) (hn.2 a ⟨ha0, h⟩)
  obtain ⟨b, hb, hne, hphi⟩ := hmate
  exact ⟨b, hb, fun h => hne (hn.1.lower_layer_unique hp ha hb h hphi), hphi⟩

/-- p 不整除 b 时，φ(b) 中的因子 p 来自某个素因子的前驱。 -/
private theorem exists_prime_pred {p b : ℕ} (hp : p.Prime) (hb : 0 < b)
    (hpb : ¬ p ∣ b) (hphi : p ∣ b.totient) :
    ∃ q : ℕ, q.Prime ∧ q ∣ b ∧ p ∣ q - 1 := by
  obtain ⟨u, v, rfl, _, hu, hv⟩ := exists_coprime_split_totient_avoid hp hb hpb
  have hu1 : u ≠ 1 := by
    rintro rfl
    exact hv (by simpa using hphi)
  obtain ⟨q, hq, hqu⟩ := Nat.exists_prime_and_dvd hu1
  exact ⟨q, hq, dvd_mul_of_dvd_left hqu v, hu q hq hqu⟩

/-- 若 m 的素因子均不超过 p，从无 p 原像中可以剥去一个恰出现一次的素因子。 -/
theorem free_preimage_step_iff {p m b : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hpm : p ∣ m) (hs : ∀ q : ℕ, q.Prime → q ∣ m → q ≤ p) (hpb : ¬ p ∣ b) :
    b.totient = m ↔ ∃ q c : ℕ, q.Prime ∧ p ∣ q - 1 ∧ b = q * c ∧
      ¬ q ∣ c ∧ (q - 1) * c.totient = m := by
  constructor
  · intro hf
    obtain ⟨q, hq, hqb, hpred⟩ := exists_prime_pred hp (Nat.totient_pos.mp (hf ▸ hm))
      hpb (hf ▸ hpm)
    obtain ⟨c, rfl⟩ := hqb
    have hpq : p < q := by
      have := hq.two_le
      have := Nat.le_of_dvd (show 0 < q - 1 by omega) hpred
      omega
    have hqc : ¬ q ∣ c := by
      intro h
      rw [Nat.totient_mul_of_prime_of_dvd hq h] at hf
      exact (not_le_of_gt hpq) (hs q hq ⟨c.totient, hf.symm⟩)
    exact ⟨q, c, hq, hpred, rfl, hqc, (Nat.totient_mul_of_prime_of_not_dvd hq hqc).symm.trans hf⟩
  · rintro ⟨q, c, hq, _, rfl, hqc, hf⟩
    rwa [Nat.totient_mul_of_prime_of_not_dvd hq hqc]

/-- 当 C 的素因子不超过 p 时，对 φ(b)=pC 的所有无 p 原像作精确分解。 -/
theorem first_layer_iff {p C b : ℕ} (hp : p.Prime) (hC : 0 < C) (hpC : ¬ p ∣ C)
    (hs : ∀ q : ℕ, q.Prime → q ∣ C → q ≤ p) (hpb : ¬ p ∣ b) :
    b.totient = p * C ↔ ∃ d c : ℕ, (1 + p * d).Prime ∧
      b = (1 + p * d) * c ∧ C = d * c.totient := by
  constructor
  · intro h
    have hb := Nat.totient_pos.mp (h ▸ Nat.mul_pos hp.pos hC)
    obtain ⟨q, hq, hqb, d, hd⟩ := exists_prime_pred hp hb hpb
      (h ▸ dvd_mul_right p C)
    have hqpos := hq.two_le
    have hdpos : 0 < d := by by_contra! hz; simp [show d = 0 by omega] at hd; omega
    have hpq : p < q := by have := Nat.le_mul_of_pos_right p hdpos; omega
    obtain ⟨c, rfl⟩ := hqb
    have hqc : ¬ q ∣ c := by
      intro hqc
      have hdv : q ∣ p * C := by
        rw [← h, Nat.totient_mul_of_prime_of_dvd hq hqc]
        exact dvd_mul_right q _
      rcases hq.dvd_mul.mp hdv with hqp | hqC
      · have := Nat.le_of_dvd hp.pos hqp; omega
      · exact (not_le_of_gt hpq) (hs q hq hqC)
    rw [Nat.totient_mul_of_prime_of_not_dvd hq hqc, hd, mul_assoc] at h
    have heq : q = 1 + p * d := by omega
    exact ⟨d, c, heq ▸ hq, by rw [← heq], (Nat.eq_of_mul_eq_mul_left hp.pos h).symm⟩
  · rintro ⟨d, c, hq, rfl, rfl⟩
    have hqc : ¬ (1 + p * d) ∣ c := by
      intro hqc
      have hpdiv : p ∣ c.totient := by
        apply dvd_trans (dvd_mul_right p d)
        simpa [Nat.totient_prime hq] using Nat.totient_dvd_of_dvd hqc
      exact hpC (dvd_mul_of_dvd_right hpdiv d)
    rw [Nat.totient_mul_of_prime_of_not_dvd hq hqc]
    simp [mul_assoc]

/-- 若 φ(n)=uC 且 p 整除 u，固定较小的原像 c 后，顶层候选素数必须为合数。 -/
theorem Counterexample.top_prime_excluded {n p u C d c : ℕ}
    (hn : Counterexample n) (hp : p.Prime) (hpn : p ∣ n) (hpu : p ∣ u)
    (hphi : n.totient = u * C) (hpC : ¬ p ∣ C)
    (hc : 0 < c) (hpc : ¬ p ∣ c) (hd : C = d * c.totient) :
    ¬ (1 + u * d).Prime := by
  intro hq
  have hpd : p ∣ u * d := dvd_mul_of_dvd_left hpu d
  have hpq : ¬ p ∣ 1 + u * d := by
    intro h
    exact hp.not_dvd_one (by simpa using Nat.dvd_sub h hpd)
  have hqc : ¬ (1 + u * d) ∣ c := by
    intro h
    have hpred := Nat.totient_dvd_of_dvd h
    rw [Nat.totient_prime hq] at hpred
    have huc : u * d ∣ c.totient := by simpa [Nat.add_comm 1] using hpred
    apply hpC
    rw [hd]
    exact dvd_mul_of_dvd_right (dvd_trans hpd huc) d
  have hval : ((1 + u * d) * c).totient = n.totient := by
    rw [Nat.totient_mul_of_prime_of_not_dvd hq hqc, hphi, hd]
    simp [Nat.add_comm 1, mul_assoc]
  have heq := hn.unique (Nat.mul_pos hq.pos hc) hval
  rw [← heq] at hpn
  exact (hp.dvd_mul.mp hpn).elim hpq hpc

/-- 完全除去 p 的幂后，最小性保证 φ(t)/(p-1) 有一个无 p 原像。 -/
theorem LeastCounterexample.stripped_layer {p e t : ℕ}
    (hn : LeastCounterexample (p ^ e * t)) (hp : p.Prime) (he : 0 < e)
    (hpt : ¬ p ∣ t) (hpf : ¬ p ∣ t.totient) :
    ∃ c : ℕ, 0 < c ∧ ¬ p ∣ c ∧ t.totient = (p - 1) * c.totient := by
  have ht := Nat.pos_of_mul_pos_left hn.1.1
  have hlt : t < p ^ e * t := by
    simpa using Nat.mul_lt_mul_of_pos_right (one_lt_pow' hp.one_lt he.ne') ht
  have hm : HasMate t := by
    by_contra h
    exact (not_le_of_gt hlt) (hn.2 t ⟨ht, h⟩)
  obtain ⟨b, hb, hne, hphi⟩ := hm
  have hpb : p ∣ b := by
    by_contra h
    have hval : (p ^ e * b).totient = (p ^ e * t).totient := by
      rw [Nat.totient_mul ((hp.coprime_iff_not_dvd.mpr h).pow_left e),
        Nat.totient_mul ((hp.coprime_iff_not_dvd.mpr hpt).pow_left e), hphi]
    exact hne (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos e)
      (hn.1.unique (Nat.mul_pos (pow_pos hp.pos e) hb) hval))
  obtain ⟨c, rfl⟩ := hpb
  have hpc : ¬ p ∣ c := by
    intro h
    apply hpf
    rw [← hphi, Nat.totient_mul_of_prime_of_dvd hp h]
    exact dvd_mul_right p _
  exact ⟨c, Nat.pos_of_mul_pos_left hb, hpc, hphi.symm.trans
    (Nat.totient_mul_of_prime_of_not_dvd hp hpc)⟩

private theorem exclude_coeff {p s t d c : ℕ}
    (hn : Counterexample (p ^ (s + 1) * t)) (hp : p.Prime) (hs : 0 < s)
    (hpt : ¬ p ∣ t) (hpf : ¬ p ∣ t.totient) (hc : 0 < c) (hpc : ¬ p ∣ c)
    (hd : (p - 1) * t.totient = d * c.totient) : ¬ (1 + p ^ s * d).Prime := by
  have hpu : p ∣ p ^ s := dvd_pow_self p hs.ne'
  have hpn : p ∣ p ^ (s + 1) * t := dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) t
  have hpred : ¬ p ∣ p - 1 := by
    have := hp.two_le
    intro h
    have := Nat.le_of_dvd (show 0 < p - 1 by omega) h
    omega
  have hphi : (p ^ (s + 1) * t).totient = p ^ s * ((p - 1) * t.totient) := by
    rw [Nat.totient_mul ((hp.coprime_iff_not_dvd.mpr hpt).pow_left _),
      Nat.totient_prime_pow_succ hp, mul_assoc]
  exact hn.top_prime_excluded hp hpn hpu hphi
    (fun h => (hp.dvd_mul.mp h).elim hpred hpf) hc hpc hd

theorem LeastCounterexample.square_predecessor_excluded {p s t : ℕ}
    (hn : LeastCounterexample (p ^ (s + 1) * t)) (hp : p.Prime) (hs : 0 < s)
    (hpt : ¬ p ∣ t) (hpf : ¬ p ∣ t.totient) :
    ¬ (1 + p ^ s * (p - 1) ^ 2).Prime := by
  obtain ⟨c, hc, hpc, hd⟩ := hn.stripped_layer hp (by omega) hpt hpf
  apply exclude_coeff hn.1 hp hs hpt hpf hc hpc
  rw [hd]; ring

private theorem dyadic_core {p c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hc : 0 < c) (hpc : ¬ p ∣ c) (j : ℕ) :
    ∃ k : ℕ, 0 < k ∧ ¬ p ∣ k ∧ k.totient = 2 ^ j * c.totient := by
  have hptwo : ¬ p ∣ 2 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  have heven : ∃ v : ℕ, 0 < v ∧ 2 ∣ v ∧ ¬ p ∣ v ∧ v.totient = c.totient := by
    by_cases h : 2 ∣ c
    · exact ⟨c, hc, h, hpc, rfl⟩
    · refine ⟨2 * c, by omega, dvd_mul_right 2 c, fun hd => (hp.dvd_mul.mp hd).elim hptwo hpc, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd Nat.prime_two h]
      simp
  obtain ⟨v, hv, h2v, hpv, hf⟩ := heven
  exact ⟨2 ^ j * v, Nat.mul_pos (by positivity) hv,
    fun h => (hp.dvd_mul.mp h).elim (fun h => hptwo (hp.dvd_of_dvd_pow h)) hpv,
    (layer_totient Nat.prime_two h2v j).trans (by rw [hf])⟩

/-- 最大奇素因子的平方前驱中，可以除去任意个因子 2。 -/
theorem LeastCounterexample.largest_prime_obstruction {p s t d j : ℕ}
    (hn : LeastCounterexample (p ^ (s + 1) * t)) (hp : p.Prime) (hs : 0 < s)
    (hp2 : p ≠ 2) (hlt : ∀ q : ℕ, q.Prime → q ∣ t → q < p)
    (hj : (p - 1) ^ 2 = d * 2 ^ j) : ¬ (1 + p ^ s * d).Prime := by
  have hpt : ¬ p ∣ t := fun h => (Nat.lt_irrefl p) (hlt p hp h)
  have hpf : ¬ p ∣ t.totient := by
    intro h
    obtain ⟨q, hq, hqt, hd⟩ := exists_prime_pred hp (Nat.pos_of_mul_pos_left hn.1.1) hpt h
    have := hlt q hq hqt
    have := hq.two_le
    have := Nat.le_of_dvd (show 0 < q - 1 by omega) hd
    omega
  obtain ⟨c, hc, hpc, hd⟩ := hn.stripped_layer hp (by omega) hpt hpf
  obtain ⟨k, hk, hpk, hf⟩ := dyadic_core hp hp2 hc hpc j
  apply exclude_coeff hn.1 hp hs hpt hpf hk hpk
  calc
    (p - 1) * t.totient = (p - 1) ^ 2 * c.totient := by rw [hd]; ring
    _ = d * k.totient := by rw [hj, hf, mul_assoc]

theorem largest_nineteen_square_excluded {t : ℕ}
    (hlt : ∀ q : ℕ, q.Prime → q ∣ t → q < 19) :
    ¬ LeastCounterexample (19 ^ 2 * t) := by
  intro hn
  have hex := LeastCounterexample.largest_prime_obstruction
    (p := 19) (s := 1) (d := 162) (j := 1) hn (by decide) (by decide)
    (by decide) hlt (by decide)
  apply hex
  change Nat.Prime 3079
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨by decide, fun m hm hmax => ?_⟩
  have hsqrt : Nat.sqrt 3079 < 56 := Nat.sqrt_lt.mpr (by decide)
  have hcheck : ∀ k : Fin 56, 2 ≤ k.val → ¬ k.val ∣ 3079 := by decide
  exact hcheck ⟨m, by omega⟩ hm

private theorem totient_one_of_even_factor {a c : ℕ} (ha : 2 ∣ a)
    (hf : ¬ 4 ∣ a*c.totient) : c.totient = 1 := by
  apply Nat.odd_totient_iff_eq_one.mp
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  intro h
  exact hf (Nat.mul_dvd_mul ha h)

/-- At an odd prime congruent to 3 modulo 4, every positive layer has
at most one odd preimage outside the multiples of p. -/
theorem prime_power_fiber_three_mod_four {p h x : ℕ} (hp : p.Prime)
    (hp4 : p % 4 = 3) (hh : 0 < h) :
    x.totient = p^h*(p-1) ↔
      (x = p^(h+1) ∨ x = 2*p^(h+1)) ∨
      ((p^h*(p-1)+1).Prime ∧ (x = p^h*(p-1)+1 ∨ x = 2*(p^h*(p-1)+1))) := by
  have hp2 := hp.two_le
  have hodd : Odd p := Nat.not_even_iff_odd.mp (by rw [even_iff_two_dvd]; omega)
  have hpred : 0 < p-1 := by omega
  have htarget := Nat.mul_pos (pow_pos hp.pos h) hpred
  have h4 : ¬ 4 ∣ p^h*(p-1) := by
    have hc := (Nat.prime_two.coprime_iff_not_dvd.mpr hodd.not_two_dvd_nat).pow 2 h
    exact fun hd => (show ¬ 4 ∣ p-1 by omega) (hc.dvd_of_dvd_mul_left hd)
  constructor
  · intro hf
    have hx := Nat.totient_pos.mp (hf ▸ htarget)
    by_cases hpx : p ∣ x
    · left
      obtain ⟨e,c,hpc,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hx.ne' p hp.ne_one
      cases e with
      | zero => exact (hpc (by simpa [he] using hpx)).elim
      | succ e =>
        rw [he, Nat.totient_mul ((hp.coprime_iff_not_dvd.mpr hpc).pow_left _),
          Nat.totient_prime_pow_succ hp] at hf
        have hc := totient_one_of_even_factor
          (dvd_mul_of_dvd_right (show 2 ∣ p-1 by omega) (p^e)) (hf ▸ h4)
        have heh : e = h := Nat.pow_right_injective hp2
          (Nat.eq_of_mul_eq_mul_right hpred (by simpa [hc] using hf))
        rcases Nat.totient_eq_one_iff.mp hc with hc | hc <;> simp [he,heh,hc,mul_comm]
    · right
      have hlarge (q : ℕ) (hq : q.Prime) (hd : q ∣ p^h*(p-1)) : q ≤ p := by
        rcases hq.dvd_mul.mp hd with hd | hd
        · exact Nat.le_of_dvd hp.pos (hq.dvd_of_dvd_pow hd)
        · have := Nat.le_of_dvd hpred hd; omega
      obtain ⟨q,c,hq,hpq,he,_,hval⟩ := (free_preimage_step_iff hp htarget
        (dvd_mul_of_dvd_left (dvd_pow_self p hh.ne') _) hlarge hpx).mp hf
      have hqp := hq.two_le
      have hle := Nat.le_of_dvd (show 0 < q-1 by omega) hpq
      have hqo := hq.eq_two_or_odd.resolve_left (by omega)
      have hc := totient_one_of_even_factor
        (show 2 ∣ q-1 by omega) (hval ▸ h4)
      rw [hc, mul_one] at hval
      have heq : q = p^h*(p-1)+1 := by omega
      refine ⟨heq ▸ hq, ?_⟩
      rcases Nat.totient_eq_one_iff.mp hc with hc | hc <;> simp [he,heq,hc,mul_comm]
  · rintro ((rfl | rfl) | ⟨hq,rfl | rfl⟩)
    · exact Nat.totient_prime_pow_succ hp _
    · rw [Nat.totient_two_mul_of_odd hodd.pow, Nat.totient_prime_pow_succ hp]
    · simp [Nat.totient_prime hq]
    · have heven : 2 ∣ p^h*(p-1) := dvd_mul_of_dvd_right (by omega) _
      have hqo : Odd (p^h*(p-1)+1) := Nat.not_even_iff_odd.mp
        (by rw [even_iff_two_dvd]; omega)
      simp [Nat.totient_two_mul_of_odd hqo, Nat.totient_prime hq]

/-- The factors 7 and 59 together force a larger prime independently
of the exponent of 59. -/
theorem LeastCounterexample.prime_827_of_59 {n : ℕ} (hn : LeastCounterexample n)
    (h59 : 59 ∣ n) : 827^2 ∣ n := by
  have h29 := hn.predecessor_support (by decide : Nat.Prime 59) h59 29
    (by decide) (by decide)
  have h7 := hn.predecessor_support (by decide : Nat.Prime 29) h29 7
    (by decide) (by decide)
  have h196 := (by decide : Nat.Coprime 4 (7^2)).mul_dvd_of_dvd_of_dvd hn.1.four_dvd
    (hn.prime_square_dvd (by decide) h7)
  have hsq := (by decide : Nat.Coprime (4*7^2) (59^2)).mul_dvd_of_dvd_of_dvd h196
    (hn.prime_square_dvd (by decide) h59)
  obtain ⟨u,hu⟩ : 826^2 ∣ n := hsq
  have hp : Nat.Prime 827 := by
    apply Nat.prime_def_le_sqrt.mpr
    refine ⟨by decide, fun s hs hmax => ?_⟩
    have hb : Nat.sqrt 827 < 29 := Nat.sqrt_lt.mpr (by decide)
    have htest : ∀ j : Fin 29, 2 ≤ j.val → ¬ j.val ∣ 827 := by decide
    exact htest ⟨s, by omega⟩ hs
  apply hn.prime_square_dvd hp
  apply hn.1.generated_prime_dvd (d := 1) (e := 826) (t := 826*u)
  · rw [hu]; ring
  · simp
  · exact fun _ _ h => dvd_mul_of_dvd_left h u
  · decide
  · exact hp

end Carmichael

#print axioms Carmichael.Counterexample.lower_layer_unique
#print axioms Carmichael.LeastCounterexample.lower_layer_exists
#print axioms Carmichael.first_layer_iff
#print axioms Carmichael.free_preimage_step_iff
#print axioms Carmichael.Counterexample.top_prime_excluded
#print axioms Carmichael.LeastCounterexample.stripped_layer
#print axioms Carmichael.LeastCounterexample.square_predecessor_excluded
#print axioms Carmichael.LeastCounterexample.largest_prime_obstruction
#print axioms Carmichael.largest_nineteen_square_excluded
#print axioms Carmichael.prime_power_fiber_three_mod_four
#print axioms Carmichael.LeastCounterexample.prime_827_of_59
