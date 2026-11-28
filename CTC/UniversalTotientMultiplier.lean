import CTC.MinimalCounterexample
import CTC.SupportParametrization
import CTC.Reduction
import Mathlib.Data.Nat.Factorization.Basic

namespace Carmichael

private theorem phi_gcd_lcm {d b : ℕ} (hd : 0 < d) :
    (d.gcd b).totient * (d.lcm b).totient = d.totient * b.totient := by
  have hg := Nat.gcd_pos_of_pos_left b hd
  have hgd := Nat.gcd_dvd_left d b
  have hs : PrimeSupportLE (d.gcd b) (d.lcm b) :=
    fun _ _ h => dvd_trans (dvd_trans h hgd) (Nat.dvd_lcm_left d b)
  have h := Nat.totient_gcd_mul_totient_mul d b
  rw [← Nat.gcd_mul_lcm d b, totient_mul_of_prime_support hs] at h
  apply Nat.eq_of_mul_eq_mul_left hg
  calc
    d.gcd b * ((d.gcd b).totient * (d.lcm b).totient) =
      (d.gcd b).totient * (d.gcd b * (d.lcm b).totient) := by ring
    _ = _ := h.trans (Nat.mul_comm _ _)

def scaledPreimage (H D b : ℕ) := (H * (D.gcd b).totient) * D.lcm b

/-- 函数值乘以 h，且新原像同时是 H * D 和原输入的倍数。 -/
theorem scaledPreimage_spec {h H D b : ℕ} (hb : 0 < b)
    (hH : 0 < H) (hD : 0 < D) (heq : h = H * D.totient) (hs : PrimeSupportLE h D) :
    0 < scaledPreimage H D b ∧ b ∣ scaledPreimage H D b ∧
      H * D ∣ scaledPreimage H D b ∧ (scaledPreimage H D b).totient = h * b.totient := by
  let g := D.gcd b
  let l := D.lcm b
  have hg : 0 < g.totient := Nat.totient_pos.mpr (Nat.gcd_pos_of_pos_left b hD)
  have hl : 0 < l := Nat.lcm_pos hD hb
  have hdv : H * g.totient ∣ h := by
    rw [heq]
    exact Nat.mul_dvd_mul_left H (Nat.totient_dvd_of_dvd (Nat.gcd_dvd_left D b))
  have hdl : D ∣ l := Nat.dvd_lcm_left D b
  unfold scaledPreimage
  change 0 < (H * g.totient) * l ∧ b ∣ (H * g.totient) * l ∧
    H * D ∣ (H * g.totient) * l ∧ ((H * g.totient) * l).totient = h * b.totient
  refine ⟨Nat.mul_pos (Nat.mul_pos hH hg) hl,
    dvd_mul_of_dvd_right (Nat.dvd_lcm_right D b) _, ?_, ?_⟩
  · rw [mul_assoc]
    exact Nat.mul_dvd_mul_left H (dvd_mul_of_dvd_right hdl _)
  · rw [totient_mul_of_prime_support (fun q hq h => dvd_trans (hs q hq (dvd_trans h hdv)) hdl),
      mul_assoc, show g.totient * l.totient = D.totient * b.totient from phi_gcd_lcm hD,
      heq, mul_assoc]

/-- 除去 p 的整块幂后，每个不同原像都由它和 D 的最大公约数决定。 -/
theorem Counterexample.stripped_fiber_iff {p e t H D b : ℕ}
    (hn : Counterexample (p ^ (e + 1) * t)) (hp : p.Prime) (hpt : ¬ p ∣ t)
    (hb : 0 < b) (hne : b ≠ t) (hH : 0 < H) (hD : 0 < D)
    (heq : p - 1 = H * D.totient) (hs : PrimeSupportLE (p - 1) D) :
    b.totient = t.totient ↔ p ∣ b ∧ scaledPreimage H D b = p * t := by
  obtain ⟨hx, hbx, _, hfx⟩ := scaledPreimage_spec hb hH hD heq hs
  constructor
  · intro hf
    have hpb : p ∣ b := by
      by_contra h
      have hv : (p ^ (e + 1) * b).totient = (p ^ (e + 1) * t).totient := by
        rw [Nat.totient_mul ((hp.coprime_iff_not_dvd.mpr h).pow_left _),
          Nat.totient_mul ((hp.coprime_iff_not_dvd.mpr hpt).pow_left _), hf]
      exact hne (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _)
        (hn.unique (Nat.mul_pos (pow_pos hp.pos _) hb) hv))
    refine ⟨hpb, Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos e) ?_⟩
    rw [← mul_assoc, ← pow_succ]
    apply hn.unique (Nat.mul_pos (pow_pos hp.pos _) hx)
    rw [totient_mul_of_prime_support (fun q hq h =>
      dvd_trans (hq.dvd_of_dvd_pow h) (dvd_trans hpb hbx)),
      hfx, hf, Nat.totient_mul ((hp.coprime_iff_not_dvd.mpr hpt).pow_left _),
      Nat.totient_prime_pow_succ hp, mul_assoc]
  · rintro ⟨_, h⟩
    rw [h, Nat.totient_mul_of_prime_of_not_dvd hp hpt] at hfx
    exact Nat.eq_of_mul_eq_mul_left (by have := hp.two_le; omega : 0 < p - 1) hfx.symm

theorem LeastCounterexample.multiplier_dvd {n p H D : ℕ} (hn : LeastCounterexample n)
    (hp : p.Prime) (hpn : p ∣ n) (hH : 0 < H) (hD : 0 < D)
    (heq : p - 1 = H * D.totient) (hs : PrimeSupportLE (p - 1) D) :
    H * D ∣ n := by
  obtain ⟨e, t, hpt, hnform⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.1.1.ne' p hp.ne_one
  cases e with
  | zero => exact (hpt (by simpa [hnform] using hpn)).elim
  | succ e =>
    have ht := Nat.pos_of_mul_pos_left (hnform ▸ hn.1.1)
    have hlt : t < n := by
      rw [hnform]
      simpa using Nat.mul_lt_mul_of_pos_right (one_lt_pow' hp.one_lt (Nat.succ_ne_zero e)) ht
    have hm : HasMate t := by
      by_contra h
      exact (not_le_of_gt hlt) (hn.2 t ⟨ht, h⟩)
    obtain ⟨b, hb, hne, hf⟩ := hm
    have hc : Counterexample (p ^ (e + 1) * t) := hnform ▸ hn.1
    have hf' := ((hc.stripped_fiber_iff hp hpt hb hne hH hD heq hs).mp hf).2
    have hdv := (scaledPreimage_spec hb hH hD heq hs).2.2.1
    rw [hf'] at hdv
    rw [hnform, pow_succ, mul_assoc]
    exact dvd_mul_of_dvd_right hdv _

/-- A prime with a supported totient multiplier is detected by totient
ratios of divisors of a unitary factor containing its predecessor support. -/
theorem LeastCounterexample.prime_iff_local_divisor_ratio {d y p H C : ℕ}
    (hn : LeastCounterexample (d*y)) (hp : p.Prime) (hpd : ¬ p ∣ d)
    (hdy : d.Coprime y) (hCy : C.Coprime y) (hH : 0 < H) (hC : 0 < C)
    (hpred : p-1 = H*C.totient) (hs : PrimeSupportLE (p-1) C) :
    p ∣ d*y ↔ ∃ z : ℕ, z ∣ d ∧ d.totient = (p-1)*z.totient := by
  have hdp := Nat.pos_of_mul_pos_right hn.1.1
  have hyp := Nat.pos_of_mul_pos_left hn.1.1
  constructor
  · intro hpn
    have hpy := (hp.dvd_mul.mp hpn).resolve_left hpd
    obtain ⟨e,v,hpv,hy⟩ := Nat.exists_eq_pow_mul_and_not_dvd hyp.ne' p hp.ne_one
    cases e with
    | zero => exact (hpv (by simpa [hy] using hpy)).elim
    | succ e =>
      have hv := Nat.pos_of_mul_pos_left (hy ▸ hyp)
      have hvy : v ∣ y := hy ▸ dvd_mul_left v _
      have hpvy : p*v ∣ y := by rw [hy, pow_succ]; exact ⟨p^e, by ring⟩
      have hdc := hdy.coprime_dvd_right hpvy
      have hcc := hCy.coprime_dvd_right hpvy
      have hw : ¬ p ∣ d*v := hp.not_dvd_mul hpd hpv
      have hval : d*y = p^(e+1)*(d*v) := by rw [hy]; ring
      have hsmall : d*v < d*y := by
        rw [hval]
        simpa using Nat.mul_lt_mul_of_pos_right
          (one_lt_pow' hp.one_lt (Nat.succ_ne_zero e)) (Nat.mul_pos hdp hv)
      have hm : HasMate (d*v) := by
        by_contra h
        exact (not_le_of_gt hsmall) (hn.2 _ ⟨Nat.mul_pos hdp hv,h⟩)
      obtain ⟨b,hb,hne,hf⟩ := hm
      have hc : Counterexample (p^(e+1)*(d*v)) := hval ▸ hn.1
      have he := ((hc.stripped_fiber_iff hp hw hb hne hH hC hpred hs).mp hf).2
      have hbe := (scaledPreimage_spec hb hH hC hpred hs).2.1
      rw [he] at hbe
      have hfactor : H*(C.gcd b).totient ∣ p-1 := by
        rw [hpred]; exact Nat.mul_dvd_mul_left _ (Nat.totient_dvd_of_dvd (Nat.gcd_dvd_left C b))
      have hcg : (p*v).Coprime (H*(C.gcd b).totient) := by
        by_contra h
        obtain ⟨r,hr,h1,h2⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
        exact (Nat.Prime.not_coprime_iff_dvd.mpr
          ⟨r,hr,hs r hr (dvd_trans h2 hfactor),h1⟩) hcc
      have hdv : p*v ∣ scaledPreimage H C b := by rw [he]; exact ⟨d, by ring⟩
      have hl : p*v ∣ C.lcm b := hcg.dvd_of_dvd_mul_left hdv
      have hbase := hcc.symm.dvd_of_dvd_mul_left
        (dvd_trans hl (Nat.lcm_dvd (dvd_mul_right C b) (dvd_mul_left b C)))
      obtain ⟨z,rfl⟩ := hbase
      obtain ⟨u,hu⟩ := hbe
      have hzd : z ∣ d := ⟨u,Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp.pos hv) (by
        calc
          p*v*d = p*(d*v) := by ring
          _ = _ := hu
          _ = p*v*(z*u) := by ring)⟩
      refine ⟨z,hzd,Nat.eq_of_mul_eq_mul_right (Nat.totient_pos.mpr hv) ?_⟩
      rw [Nat.totient_mul (hdc.symm.coprime_dvd_right hzd),
        Nat.totient_mul_of_prime_of_not_dvd hp hpv,
        Nat.totient_mul (hdy.coprime_dvd_right hvy)] at hf
      calc
        d.totient*v.totient = _ := hf.symm
        _ = ((p-1)*z.totient)*v.totient := by ring
  · rintro ⟨z,hzd,hz⟩
    by_contra hpn
    have hpy : ¬ p ∣ y := fun h => hpn (dvd_mul_of_dvd_right h d)
    have hpzy := hp.not_dvd_mul (fun h => hpd (dvd_trans h hzd)) hpy
    have he := hn.1.unique (Nat.mul_pos hp.pos (Nat.mul_pos (Nat.pos_of_dvd_of_pos hzd hdp) hyp)) (show
        (p*(z*y)).totient = (d*y).totient by
      rw [Nat.totient_mul_of_prime_of_not_dvd hp hpzy,
        Nat.totient_mul (hdy.coprime_dvd_left hzd), Nat.totient_mul hdy, hz]; ring)
    exact hpn (he ▸ dvd_mul_right p (z*y))

theorem LeastCounterexample.not_eight_dvd {n : ℕ} (hn : LeastCounterexample n) : ¬ 8 ∣ n := by
  rintro ⟨k, hk⟩
  have hpos := hn.1.1
  rw [hk] at hpos
  have hm : HasMate (4 * k) := by
    by_contra h
    have := hn.2 (4 * k) ⟨by omega, h⟩
    omega
  apply hn.1.2
  simpa [hk, ← mul_assoc] using hasMate_two_mul_of_four_dvd (dvd_mul_right 4 k) hm

theorem LeastCounterexample.not_seventythree_dvd {n : ℕ} (hn : LeastCounterexample n) :
    ¬ 73 ∣ n := by
  intro h
  have hs : PrimeSupportLE 72 6 := by
    intro q hq hq72
    exact hq.dvd_of_dvd_pow (dvd_trans hq72 (by decide : 72 ∣ 6 ^ 3))
  have hdiv := hn.multiplier_dvd (p := 73) (H := 36) (D := 6)
    (by decide) h (by decide) (by decide) (by decide) hs
  exact hn.not_eight_dvd (dvd_trans (by decide : 8 ∣ 36 * 6) hdiv)

/-- 去掉与余因子互素且素因子对前驱封闭的一块，余因子的原像只能是它自身或两倍。 -/
theorem Counterexample.closed_block_fiber {D y b : ℕ}
    (hn : Counterexample (D * y)) (hcop : D.Coprime y)
    (hs : PrimeSupportLE D.totient D) (hb : 0 < b) (hf : b.totient = y.totient) :
    b = y ∨ b = 2 * y := by
  have hD := Nat.pos_of_mul_pos_right hn.1
  have hy := Nat.pos_of_mul_pos_left hn.1
  obtain ⟨hx, hbx, _, hfx⟩ := scaledPreimage_spec (H := 1) hb (by decide) hD
    (by simp : D.totient = 1 * D.totient) hs
  have heq := hn.unique hx (hfx.trans (by rw [hf, Nat.totient_mul hcop]))
  rw [heq] at hbx
  let g := D.gcd b
  have hgD : g ∣ D := Nat.gcd_dvd_left D b
  have hfg : y.Coprime g.totient := by
    by_contra hc
    obtain ⟨r, hr, hry, hrg⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨r, hr, hs r hr (dvd_trans hrg (Nat.totient_dvd_of_dvd hgD)), hry⟩) hcop
  have hid : g.totient * b = g * y := by
    apply Nat.eq_of_mul_eq_mul_left hD
    calc
      D * (g.totient * b) = g.totient * (D * b) := by ring
      _ = g.totient * (g * D.lcm b) := by rw [Nat.gcd_mul_lcm]
      _ = g * scaledPreimage 1 D b := by unfold scaledPreimage; dsimp [g]; ring
      _ = D * (g * y) := by rw [heq]; ring
  have hyb : y ∣ b := hfg.dvd_of_dvd_mul_left (hid ▸ dvd_mul_left y g)
  obtain ⟨u, rfl⟩ := hyb
  have huD : u ∣ D := by
    obtain ⟨v, hv⟩ := hbx
    refine ⟨v, Nat.eq_of_mul_eq_mul_left hy ?_⟩
    calc
      y * D = D * y := Nat.mul_comm _ _
      _ = _ := hv.trans (by ring)
  rw [Nat.totient_mul (hcop.coprime_dvd_left huD).symm] at hf
  have hu1 : u.totient = 1 := Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr hy)
    (by simpa using hf)
  rcases Nat.totient_eq_one_iff.mp hu1 with h | h <;> simp [h, Nat.mul_comm]

/-- 去掉较小素数的完整幂后，剩余奇数的欧拉函数值恰有两个原像。 -/
theorem LeastCounterexample.upper_tail_fiber {D y b : ℕ}
    (hn : LeastCounterexample (D * y)) (hy : Odd y)
    (hsep : ∀ r q : ℕ, r.Prime → r ∣ D → q.Prime → q ∣ y → r < q) :
    b.totient = y.totient ↔ b = y ∨ b = 2 * y := by
  have hcop : D.Coprime y := by
    by_contra h
    obtain ⟨r, hr, hrD, hry⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    exact (Nat.lt_irrefl r) (hsep r r hr hrD hr hry)
  have hD := Nat.pos_of_mul_pos_right hn.1.1
  have hY := Nat.pos_of_mul_pos_left hn.1.1
  have hs : PrimeSupportLE D.totient D := by
    intro q hq hqphi
    by_contra hqD
    have hqn := hn.totient_support q hq (dvd_trans hqphi
      (Nat.totient_dvd_of_dvd (dvd_mul_right D y)))
    have hqy := (hq.dvd_mul.mp hqn).resolve_left hqD
    obtain ⟨u, v, huv, _, hu, hv⟩ := exists_coprime_split_totient_avoid hq hD hqD
    have hu1 : u ≠ 1 := by
      rintro rfl
      exact hv (by simpa [huv] using hqphi)
    obtain ⟨r, hr, hru⟩ := Nat.exists_prime_and_dvd hu1
    have hrD : r ∣ D := huv ▸ dvd_mul_of_dvd_left hru v
    have := hsep r q hr hrD hq hqy
    have := hr.two_le
    have := Nat.le_of_dvd (show 0 < r - 1 by omega) (hu r hr hru)
    omega
  constructor
  · intro hf
    exact hn.1.closed_block_fiber hcop hs (Nat.totient_pos.mp (hf ▸ Nat.totient_pos.mpr hY)) hf
  · rintro (rfl | rfl)
    · rfl
    · exact Nat.totient_two_mul_of_odd hy

/-- 用 C 的欧拉函数值和 H 补回目标后，整层原像等于 D 的约数上的一个有限原像集。 -/
theorem Counterexample.weighted_block_fiber {D y C H h b : ℕ} (hn : Counterexample (D * y))
    (hcop : D.Coprime y) (hCD : C ∣ D) (hH : 0 < H) (hC : 0 < C)
    (hs : PrimeSupportLE (H * C.totient) C) (hw : (H * C.totient) * h = D.totient)
    (hb : 0 < b) :
    b.totient = h * y.totient ↔ ∃ u, u ∣ D ∧ b = y * u ∧ u.totient = h := by
  have hy := Nat.pos_of_mul_pos_left hn.1
  constructor
  · intro hf
    obtain ⟨hx, hbx, _, hfx⟩ := scaledPreimage_spec hb hH hC rfl hs
    have heq := hn.unique hx (hfx.trans (by rw [hf, ← mul_assoc, hw, Nat.totient_mul hcop]))
    rw [heq] at hbx
    have hdv : H * (C.gcd b).totient ∣ H * C.totient :=
      Nat.mul_dvd_mul_left H (Nat.totient_dvd_of_dvd (Nat.gcd_dvd_left C b))
    have hcy : y.Coprime C := (hcop.coprime_dvd_left hCD).symm
    have hgy : y.Coprime (H * (C.gcd b).totient) := by
      by_contra hc
      obtain ⟨q, hq, hqy, hqg⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
      exact (Nat.Prime.not_coprime_iff_dvd.mpr
        ⟨q, hq, hqy, hs q hq (dvd_trans hqg hdv)⟩) hcy
    have hyl : y ∣ C.lcm b := hgy.dvd_of_dvd_mul_left
      (show y ∣ scaledPreimage H C b from heq ▸ dvd_mul_left y D)
    have hyb := hcy.dvd_of_dvd_mul_left (dvd_trans hyl
      (Nat.lcm_dvd (dvd_mul_right C b) (dvd_mul_left b C)))
    obtain ⟨u, rfl⟩ := hyb
    have huD : u ∣ D := by
      obtain ⟨v, hv⟩ := hbx
      exact ⟨v, Nat.eq_of_mul_eq_mul_left hy ((Nat.mul_comm y D).trans (hv.trans (by ring)))⟩
    rw [Nat.totient_mul (hcop.coprime_dvd_left huD).symm, Nat.mul_comm h] at hf
    exact ⟨u, huD, rfl, Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr hy) hf⟩
  · rintro ⟨u, huD, rfl, hu⟩
    rw [Nat.totient_mul (hcop.coprime_dvd_left huD).symm, hu, Nat.mul_comm]

/-- 若较小约数 u 落在这一层，同一层必有第二个 D 的约数。 -/
theorem LeastCounterexample.second_divisor_in_layer {D y C H u : ℕ}
    (hn : LeastCounterexample (D * y)) (hcop : D.Coprime y) (hCD : C ∣ D)
    (hH : 0 < H) (hC : 0 < C) (hs : PrimeSupportLE (H * C.totient) C)
    (hu : u ∣ D) (hlt : u < D) (hw : (H * C.totient) * u.totient = D.totient) :
    ∃ v, v ∣ D ∧ v ≠ u ∧ v.totient = u.totient := by
  have hy := Nat.pos_of_mul_pos_left hn.1.1
  have hD := Nat.pos_of_mul_pos_right hn.1.1
  have hu0 : 0 < u := Nat.pos_of_dvd_of_pos hu hD
  have hyu : y * u < D * y := by simpa [mul_comm] using Nat.mul_lt_mul_of_pos_left hlt hy
  have hm : HasMate (y * u) := by
    by_contra h
    exact (not_le_of_gt hyu) (hn.2 _ ⟨Nat.mul_pos hy hu0, h⟩)
  obtain ⟨b, hb, hne, hf⟩ := hm
  rw [Nat.totient_mul (hcop.coprime_dvd_left hu).symm, Nat.mul_comm y.totient] at hf
  obtain ⟨v, hv, heq, hphi⟩ := (hn.1.weighted_block_fiber hcop hCD hH hC hs hw hb).mp hf
  exact ⟨v, hv, fun h => hne (h ▸ heq), hphi⟩

/-- 六只包含素数 2 和 3；H 是这两个素数的幂的乘积。 -/
private theorem six_support (i j : ℕ) : PrimeSupportLE ((2 ^ i * 3 ^ j) * (6 : ℕ).totient) 6 := by
  intro q hq h
  rcases hq.dvd_mul.mp h with h | h
  · rcases hq.dvd_mul.mp h with h | h
    · exact dvd_trans (hq.dvd_of_dvd_pow h) (by decide : 2 ∣ 6)
    · exact dvd_trans (hq.dvd_of_dvd_pow h) (by decide : 3 ∣ 6)
  · exact dvd_trans h (by decide : (6 : ℕ).totient ∣ 6)

private theorem three_block {a j i y b : ℕ} (hn : Counterexample ((4 * 3 ^ (a+1)) * y))
    (hc : (4 * 3 ^ (a+1)).Coprime y) (hj : j ≤ a) (hi : i ≤ 1) (hb : 0 < b) :
    b.totient = (2 ^ i * 3 ^ j) * y.totient ↔
    ∃ u, u ∣ 4 * 3 ^ (a+1) ∧ b = y * u ∧ u.totient = 2 ^ i * 3 ^ j := by
  apply hn.weighted_block_fiber (C := 6) (H := 2 ^ (1-i) * 3 ^ (a-j)) hc
    (show 6 ∣ 4 * 3 ^ (a+1) from ⟨2 * 3 ^ a, by rw [pow_succ]; ring⟩)
    (by positivity) (by decide) (six_support _ _) _ hb
  have h4 : (4 : ℕ).Coprime (3 ^ (a+1)) := (by decide : Nat.Coprime 4 3).pow_right _
  rw [Nat.totient_mul h4, Nat.totient_prime_pow_succ (by decide : Nat.Prime 3)]
  have h2 : 2 ^ (1-i) * 2 ^ i = (2 : ℕ) := by rw [← pow_add, Nat.sub_add_cancel hi, pow_one]
  have h3 : 3 ^ (a-j) * 3 ^ j = (3 : ℕ) ^ a := by rw [← pow_add, Nat.sub_add_cancel hj]
  rw [show (6 : ℕ).totient = 2 by decide, show (4 : ℕ).totient = 2 by decide]
  calc
    _ = (2 ^ (1-i) * 2 ^ i) * (3 ^ (a-j) * 3 ^ j) * 2 := by ring
    _ = _ := by rw [h2, h3]; ring

theorem Counterexample.three_gap {a j y b : ℕ} (hn : Counterexample ((4 * 3 ^ (a+1)) * y))
    (hc : (4 * 3 ^ (a+1)).Coprime y) (hj : j ≤ a) (hjpos : 0 < j) (hb : 0 < b) :
    b.totient ≠ 3 ^ j * y.totient := by
  intro hf
  obtain ⟨u, _, _, hu⟩ := (three_block (i := 0) hn hc hj (by decide) hb).mp (by simpa using hf)
  simp only [pow_zero, one_mul] at hu
  have ho : Odd u.totient := hu ▸ (show Odd ((3 : ℕ) ^ j) from (by decide : Odd (3 : ℕ)).pow)
  have h1 : u.totient = 1 := Nat.odd_totient_iff_eq_one.mp ho
  have := one_lt_pow' (by decide : 1 < (3 : ℕ)) hjpos.ne'
  omega

theorem Counterexample.three_double_fiber {a j y b : ℕ}
    (hn : Counterexample ((4 * 3 ^ (a+1)) * y)) (hc : (4 * 3 ^ (a+1)).Coprime y)
    (hj : j ≤ a) (hjpos : 0 < j) (hb : 0 < b) :
    b.totient = (2 * 3 ^ j) * y.totient ↔
      b = y * 3 ^ (j+1) ∨ b = y * (2 * 3 ^ (j+1)) := by
  have hiff := three_block (i := 1) hn hc hj (by decide) hb
  simp only [pow_one] at hiff
  rw [hiff]
  have hp : Nat.Prime 3 := by decide
  have hpow : (3 : ℕ) ^ (j+1) ∣ 3 ^ (a+1) := pow_dvd_pow 3 (by omega)
  have hphi : ((3 : ℕ) ^ (j+1)).totient = 2 * 3 ^ j := by
    rw [Nat.totient_prime_pow_succ hp]; simp [mul_comm]
  constructor
  · rintro ⟨u, hu, rfl, hf⟩
    obtain ⟨k, v, hv, heq⟩ := Nat.exists_eq_pow_mul_and_not_dvd
      (show u ≠ 0 from fun hz => by subst u; simp at hb) 3 hp.ne_one
    cases k with
    | zero =>
      have h3u : ¬ 3 ∣ u := by simpa [heq] using hv
      have hu4 := ((hp.coprime_iff_not_dvd.mpr h3u).pow_left (a+1)).symm.dvd_of_dvd_mul_right hu
      have hle := le_trans (Nat.totient_le u) (Nat.le_of_dvd (by decide : 0 < 4) hu4)
      have := Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) (show 1 ≤ j by omega)
      simp only [pow_one] at this
      omega
    | succ k =>
      rw [heq, Nat.totient_mul ((hp.coprime_iff_not_dvd.mpr hv).pow_left _),
        Nat.totient_prime_pow_succ hp] at hf
      have he : 3 ^ k * v.totient = 3 ^ j := by
        apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
        exact (show 2 * (3 ^ k * v.totient) = 3 ^ k * (3 - 1) * v.totient by ring).trans hf
      have ho : Odd (3 ^ k * v.totient) := he ▸ (show Odd ((3 : ℕ) ^ j) from (by decide : Odd (3 : ℕ)).pow)
      have hv1 := Nat.odd_totient_iff_eq_one.mp (Nat.odd_mul.mp ho).2
      have hkj : k = j := Nat.pow_right_injective hp.two_le
        (by simpa [hv1] using he)
      rcases Nat.totient_eq_one_iff.mp hv1 with hv' | hv' <;> simp [heq, hkj, hv', mul_comm]
  · rintro (rfl | rfl)
    · exact ⟨_, dvd_mul_of_dvd_right hpow 4, rfl, hphi⟩
    · refine ⟨_, Nat.mul_dvd_mul (by decide : 2 ∣ 4) hpow, rfl, ?_⟩
      rw [Nat.totient_two_mul_of_odd ((by decide : Odd (3 : ℕ)).pow), hphi]

/-- 对任意原像都能实现的 p-1 倍构造，其输出性质也适用于最小反例。 -/
theorem LeastCounterexample.inherits_prime_scale {n p : ℕ} {P : ℕ → Prop}
    (hn : LeastCounterexample n) (hp : p.Prime) (hpn : p ∣ n)
    (hscale : ∀ b : ℕ, 0 < b → ∃ x, 0 < x ∧ P x ∧ x.totient = (p-1) * b.totient) :
    P n := by
  obtain ⟨e, t, hpt, hnt⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.1.1.ne' p hp.ne_one
  cases e with
  | zero => exact (hpt (by simpa [hnt] using hpn)).elim
  | succ e =>
    have ht := Nat.pos_of_mul_pos_left (hnt ▸ hn.1.1)
    have hlt : t < n := by
      rw [hnt]; simpa using Nat.mul_lt_mul_of_pos_right (one_lt_pow' hp.one_lt (Nat.succ_ne_zero e)) ht
    have hm : HasMate t := by
      by_contra h
      exact (not_le_of_gt hlt) (hn.2 t ⟨ht, h⟩)
    obtain ⟨b, hb, hne, hf⟩ := hm
    have hpb : p ∣ b := by
      by_contra h
      have hv : (p ^ (e+1) * b).totient = n.totient := by
        rw [hnt, Nat.totient_mul ((hp.coprime_iff_not_dvd.mpr h).pow_left _),
          Nat.totient_mul ((hp.coprime_iff_not_dvd.mpr hpt).pow_left _), hf]
      have hx := hn.1.unique (Nat.mul_pos (pow_pos hp.pos _) hb) hv
      rw [hnt] at hx
      exact hne (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) hx)
    obtain ⟨x, hx, hP, hfx⟩ := hscale _ (Nat.mul_pos (pow_pos hp.pos e) hb)
    have hv : x.totient = n.totient := by
      rw [hfx, totient_mul_of_prime_support (fun q hq h => dvd_trans (hq.dvd_of_dvd_pow h) hpb),
        hf, hnt, Nat.totient_mul ((hp.coprime_iff_not_dvd.mpr hpt).pow_left _),
        Nat.totient_prime_pow_succ hp]
      ring
    exact hn.1.unique hx hv ▸ hP

private theorem four_three_scale (k b : ℕ) (hb : 0 < b) :
    ∃ x : ℕ, 0 < x ∧ (8 ∣ x ∨ ∃ w, x = 3 ^ (k+1) * w ∧ ¬ 3 ∣ w) ∧
      x.totient = (4 * 3 ^ k) * b.totient := by
  have hev : ∃ v : ℕ, 0 < v ∧ 2 ∣ v ∧ v.totient = b.totient := by
    by_cases h : 2 ∣ b
    · exact ⟨b, hb, h, rfl⟩
    · refine ⟨2 * b, by omega, dvd_mul_right 2 b, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd Nat.prime_two h]; simp
  obtain ⟨v, hv, h2, hφ⟩ := hev
  by_cases h3 : 3 ∣ v
  · refine ⟨(4 * 3 ^ k) * v, by positivity, Or.inl ?_, ?_⟩
    · obtain ⟨w, hw⟩ := h2
      exact ⟨3^k * w, by rw [hw]; ring⟩
    · rw [totient_mul_of_prime_support, hφ]
      intro q hq hqdiv
      rcases hq.dvd_mul.mp hqdiv with h | h
      · exact dvd_trans (hq.dvd_of_dvd_pow (show q ∣ 2^2 from h)) h2
      · exact dvd_trans (hq.dvd_of_dvd_pow h) h3
  · have h32 : ¬ 3 ∣ 2 * v := fun h => ((by decide : Nat.Prime 3).dvd_mul.mp h).elim (by decide) h3
    refine ⟨3^(k+1) * (2*v), by positivity, Or.inr ⟨_, rfl, h32⟩, ?_⟩
    rw [Nat.totient_mul (((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr h32).pow_left _),
      Nat.totient_prime_pow_succ (by decide : Nat.Prime 3),
      Nat.totient_mul_of_prime_of_dvd Nat.prime_two h2, hφ]; ring

/-- 当 4 * 3^k + 1 是素数时，它是否出现完全确定 3 的指数是否为 k+1。 -/
theorem LeastCounterexample.four_three_prime_iff {n p k : ℕ} (hn : LeastCounterexample n)
    (hp : p.Prime) (hform : p = 4 * 3 ^ k + 1) :
    p ∣ n ↔ ∃ w : ℕ, n = 3 ^ (k+1) * w ∧ ¬ 3 ∣ w := by
  constructor
  · intro h
    have hpred : p - 1 = 4 * 3 ^ k := by omega
    have hh : 8 ∣ n ∨ ∃ w : ℕ, n = 3 ^ (k+1) * w ∧ ¬ 3 ∣ w :=
      hn.inherits_prime_scale hp h (fun b hb => by simpa [hpred] using four_three_scale k b hb)
    exact hh.resolve_left hn.not_eight_dvd
  · rintro ⟨w, hw, h3w⟩
    have h4n := hn.1.four_dvd
    rw [hw] at h4n
    have h4w := ((by decide : Nat.Coprime 4 3).pow_right (k+1)).dvd_of_dvd_mul_left h4n
    obtain ⟨v, hv⟩ := h4w
    apply hn.1.generated_prime_dvd (d := 3 ^ (k+1)) (e := 2) (t := 2*v)
    · rw [hw, hv]; ring
    · rw [show 2 * (2*v) = w by omega]
      exact ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr h3w).pow_left _
    · exact fun q _ h => dvd_mul_of_dvd_left h v
    · rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 3), hform]; ring
    · exact hp

/-- 当 2 * 3^k + 1 是素数时，它检测 3 的指数是否至少为 k+1。 -/
theorem LeastCounterexample.two_three_prime_iff {n p k : ℕ} (hn : LeastCounterexample n)
    (hp : p.Prime) (hform : p = 2 * 3 ^ k + 1) :
    p ∣ n ↔ 3 ^ (k+1) ∣ n := by
  constructor
  · intro h
    have hs : PrimeSupportLE (p - 1) 6 := by
      have he : p - 1 = (2^0 * 3^k) * (6 : ℕ).totient := by
        rw [hform, show (6 : ℕ).totient = 2 by decide]; simp [mul_comm]
      rw [he]; exact six_support 0 k
    have hd := hn.multiplier_dvd hp h (H := 3^k) (D := 6) (by positivity) (by decide)
      (by rw [hform, show (6 : ℕ).totient = 2 by decide]; simp [mul_comm]) hs
    exact dvd_trans (show 3^(k+1) ∣ 3^k * 6 from ⟨2, by rw [pow_succ]; ring⟩) hd
  · intro h
    have hd := ((by decide : Nat.Coprime 4 3).pow_right (k+1)).mul_dvd_of_dvd_of_dvd hn.1.four_dvd h
    obtain ⟨v, hv⟩ := hd
    apply hn.1.generated_prime_dvd (d := 1) (e := 2*3^k) (t := 6*v)
    · rw [hv, pow_succ]; ring
    · simp
    · intro q hq hqdiv
      apply dvd_mul_of_dvd_left _ v
      rcases hq.dvd_mul.mp hqdiv with h | h
      · exact dvd_trans h (by decide : 2 ∣ 6)
      · exact dvd_trans (hq.dvd_of_dvd_pow h) (by decide : 3 ∣ 6)
    · simp [hform, Nat.add_comm]
    · exact hp

theorem LeastCounterexample.thirteen_iff_not_nineteen {n : ℕ} (hn : LeastCounterexample n) :
    13 ∣ n ↔ ¬ 19 ∣ n := by
  have h13 := hn.four_three_prime_iff (p := 13) (k := 1) (by decide) (by decide)
  have h19 := hn.two_three_prime_iff (p := 19) (k := 2) (by decide) (by decide)
  have h3 : 3 ∣ n := by
    obtain ⟨v, hv⟩ := hn.1.four_dvd
    apply hn.1.generated_prime_dvd (d := 1) (e := 2) (t := 2*v)
    · rw [hv]; ring
    · simp
    · exact fun q _ h => dvd_mul_of_dvd_left h v
    · decide
    · decide
  obtain ⟨v, hv⟩ := hn.prime_square_dvd (by decide : Nat.Prime 3) h3
  rw [h13, h19]
  norm_num at hv ⊢
  constructor
  · rintro ⟨w, hw, h3w⟩; omega
  · intro h; exact ⟨v, hv, by omega⟩

/-- 奇数 d 的前驱素因子都在 2d 中时，2φ(d)+1 检测 d 是否为酉约数。 -/
theorem LeastCounterexample.odd_unitary_marker {n d p : ℕ} (hn : LeastCounterexample n)
    (hd : 0 < d) (ho : Odd d) (hs : PrimeSupportLE d.totient (2*d))
    (hp : p.Prime) (he : p = 2*d.totient + 1) :
    p ∣ n ↔ ∃ w : ℕ, n = d*w ∧ d.Coprime w := by
  have h2d : Nat.Coprime 2 d := Nat.prime_two.coprime_iff_not_dvd.mpr ho.not_two_dvd_nat
  constructor
  · intro hpn
    have hh : 8 ∣ n ∨ ∃ w : ℕ, n = d*w ∧ d.Coprime w := by
      apply hn.inherits_prime_scale hp hpn
      intro b hb
      let D := 2*d
      let g := D.gcd b
      let L := D.lcm b
      have hfD : D.totient = d.totient := Nat.totient_two_mul_of_odd ho
      have heq : p-1 = 2 * D.totient := by rw [he, hfD]; simp
      have hs' : PrimeSupportLE (p-1) D := by
        rw [heq, hfD]
        intro r hr h
        exact (hr.dvd_mul.mp h).elim (fun h => dvd_mul_of_dvd_left h d) (hs r hr)
      obtain ⟨hx, _, _, hf⟩ := scaledPreimage_spec hb (by decide : 0 < 2)
        (show 0 < D by dsimp [D]; positivity) heq hs'
      refine ⟨_, hx, ?_, hf⟩
      change 8 ∣ (2*g.totient)*L ∨ ∃ w : ℕ, (2*g.totient)*L = d*w ∧ d.Coprime w
      have hDL : D ∣ L := Nat.dvd_lcm_left D b
      by_cases h2g : 2 ∣ g.totient
      · left
        have h2L := dvd_trans (dvd_mul_right 2 d) hDL
        obtain ⟨v, hv⟩ := h2g
        obtain ⟨z, hz⟩ := h2L
        exact ⟨v*z, by rw [hv, hz]; ring⟩
      · have hfg : g.totient = 1 :=
          Nat.odd_totient_iff_eq_one.mp (by rwa [← Nat.not_even_iff_odd, even_iff_two_dvd])
        have hg2 : g ∣ 2 := by
          rcases Nat.totient_eq_one_iff.mp hfg with h | h <;> simp [h]
        have hdb : d.Coprime b := by
          by_contra hc
          obtain ⟨r, hr, hrd, hrb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
          have hr2 := dvd_trans (Nat.dvd_gcd (dvd_mul_of_dvd_right hrd 2) hrb) hg2
          exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨r, hr, hr2, hrd⟩) h2d
        have hdL := dvd_trans (dvd_mul_left d 2) hDL
        obtain ⟨z, hz⟩ := hdL
        have hLb : L ∣ D*b := Nat.lcm_dvd (dvd_mul_right D b) (dvd_mul_left b D)
        have hzdiv : z ∣ 2*b := by
          obtain ⟨u, hu⟩ := hLb
          refine ⟨u, Nat.eq_of_mul_eq_mul_left hd ?_⟩
          calc
            d*(2*b) = D*b := by dsimp [D]; ring
            _ = _ := hu.trans (by rw [hz]; ring)
        have hdz := (Nat.coprime_mul_iff_right.mpr ⟨h2d.symm, hdb⟩).coprime_dvd_right hzdiv
        exact Or.inr ⟨2*z, by rw [hfg, hz]; ring, Nat.coprime_mul_iff_right.mpr ⟨h2d.symm, hdz⟩⟩
    exact hh.resolve_left hn.not_eight_dvd
  · rintro ⟨w, hw, hcop⟩
    have h4 := hn.1.four_dvd
    rw [hw] at h4
    have h4d : Nat.Coprime 4 d := h2d.pow_left 2
    obtain ⟨v, hv⟩ := h4d.dvd_of_dvd_mul_left h4
    apply hn.1.generated_prime_dvd (d := d) (e := 2) (t := 2*v)
    · rw [hw, hv]; ring
    · rwa [show 2*(2*v) = w by omega]
    · exact fun q _ h => dvd_mul_of_dvd_left h v
    · omega
    · exact hp

/-- 标记中的任一素因子若只出现一次，就能在全部分支排除该标记素数。 -/
theorem LeastCounterexample.exclude_marker_of_simple_factor {n d p r : ℕ}
    (hn : LeastCounterexample n) (hd : 0 < d) (ho : Odd d)
    (hs : PrimeSupportLE d.totient (2*d)) (hp : p.Prime) (he : p = 2*d.totient+1)
    (hr : r.Prime) (hrd : r ∣ d) (hr2 : ¬ r^2 ∣ d) : ¬ p ∣ n := by
  intro h
  obtain ⟨w, hw, hcop⟩ := (hn.odd_unitary_marker hd ho hs hp he).mp h
  have hrn : r ∣ n := hw ▸ dvd_mul_of_dvd_left hrd w
  have hsq := hn.prime_square_dvd hr hrn
  rw [hw] at hsq
  exact hr2 (((hcop.coprime_dvd_left hrd).pow_left 2).dvd_of_dvd_mul_right hsq)

theorem LeastCounterexample.not_8233_dvd {n : ℕ} (hn : LeastCounterexample n) : ¬ 8233 ∣ n := by
  have hf : (3*7^4 : ℕ).totient = 4116 := by
    rw [Nat.totient_mul (by decide : Nat.Coprime 3 (7^4)), Nat.totient_prime (by decide : Nat.Prime 3),
      show (7^4 : ℕ).totient = 7^3*(7-1) from Nat.totient_prime_pow_succ (by decide : Nat.Prime 7) 3] <;> decide
  apply hn.exclude_marker_of_simple_factor (d := 3*7^4) (r := 3)
    (by decide) (by decide) _ _ (by rw [hf]) (by decide) (by decide) (by decide)
  · intro q hq h
    rw [hf] at h
    exact hq.dvd_of_dvd_pow (dvd_trans h (by decide : 4116 ∣ (2*(3*7^4))^2))
  · apply Nat.prime_def_le_sqrt.mpr
    refine ⟨by decide, fun r hr hmax => ?_⟩
    have hs : Nat.sqrt 8233 < 91 := Nat.sqrt_lt.mpr (by decide)
    have hall : ∀ k : Fin 91, 2 ≤ k.val → ¬ k.val ∣ 8233 := by decide
    exact hall ⟨r, by omega⟩ hr

private theorem prime_757 : Nat.Prime 757 := by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨by decide, fun s hs hmax => ?_⟩
  have hb : Nat.sqrt 757 < 28 := Nat.sqrt_lt.mpr (by decide)
  have ht : ∀ j : Fin 28, 2 ≤ j.val → ¬ j.val ∣ 757 := by decide
  exact ht ⟨s,by omega⟩ hs

set_option maxRecDepth 4096 in
private theorem prime_47629 : Nat.Prime 47629 := by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨by decide, fun s hs hmax => ?_⟩
  have hb : Nat.sqrt 47629 < 219 := Nat.sqrt_lt.mpr (by decide)
  have ht : ∀ j : Fin 219, 2 ≤ j.val → ¬ j.val ∣ 47629 := by decide
  exact ht ⟨s,by omega⟩ hs

/-- The two primes impose incompatible requirements on the powers of 3 and 7. -/
theorem LeastCounterexample.incompatible_757_47629 {n : ℕ} (hn : LeastCounterexample n)
    (h757 : 757 ∣ n) (h47629 : 47629 ∣ n) : False := by
  have hd := hn.multiplier_dvd prime_47629 h47629 (H := 3969) (D := 42)
    (by decide) (by decide) (by decide) (fun s hs h =>
      hs.dvd_of_dvd_pow (dvd_trans h (by decide : 47629-1 ∣ 42^5)))
  have hpower := hn.inherits_prime_scale prime_757 h757
    (P := fun m => 3^5 ∣ m → 7^3 ∣ m → 8 ∣ m) (by
      intro b hb
      let g := Nat.gcd 42 b
      let L := Nat.lcm 42 b
      obtain ⟨hx,_,_,hf⟩ := scaledPreimage_spec hb (H := 63) (D := 42)
        (by decide) (by decide) (by decide : 757-1 = 63*(42 : ℕ).totient)
        (fun s hs h => hs.dvd_of_dvd_pow (dvd_trans h (by decide : 757-1 ∣ 42^3)))
      refine ⟨_,hx,?_,hf⟩
      change 3^5 ∣ 63*g.totient*L → 7^3 ∣ 63*g.totient*L → 8 ∣ 63*g.totient*L
      intro h3 h7
      have hbound : 63*g.totient*L ∣ 31752*b := by
        have h := Nat.mul_dvd_mul
          (Nat.mul_dvd_mul_left 63 (Nat.totient_dvd_of_dvd (Nat.gcd_dvd_left 42 b)))
          (Nat.lcm_dvd (dvd_mul_right 42 b) (dvd_mul_left b 42))
        simpa only [g,L,show (42 : ℕ).totient = 12 by decide, ← mul_assoc,
          show (63*12*42 : ℕ) = 31752 by decide] using h
      have hb3 : 81*3 ∣ (81*392)*b := dvd_trans h3 hbound
      have hb7 : 49*7 ∣ (49*648)*b := dvd_trans h7 hbound
      rw [mul_assoc, Nat.mul_dvd_mul_iff_left (by decide : 0 < 81)] at hb3
      rw [mul_assoc, Nat.mul_dvd_mul_iff_left (by decide : 0 < 49)] at hb7
      have hg : 21 ∣ g := Nat.dvd_gcd (by decide)
        ((by decide : Nat.Coprime 3 7).mul_dvd_of_dvd_of_dvd
          (((by decide : Nat.Prime 3).dvd_mul.mp hb3).resolve_left (by decide))
          (((by decide : Nat.Prime 7).dvd_mul.mp hb7).resolve_left (by decide)))
      have h4g : 4 ∣ g.totient := dvd_trans (by decide : 4 ∣ (21 : ℕ).totient)
        (Nat.totient_dvd_of_dvd hg)
      have h2L : 2 ∣ L := dvd_trans (by decide : 2 ∣ 42) (Nat.dvd_lcm_left 42 b)
      have := Nat.mul_dvd_mul (dvd_mul_of_dvd_right h4g 63) h2L
      exact this)
  exact hn.not_eight_dvd (hpower (dvd_trans (by decide) hd) (dvd_trans (by decide) hd))

theorem LeastCounterexample.exclude_progression_757_47629 {n r : ℕ}
    (hn : LeastCounterexample n) (hr : r.Prime)
    (h : 757*47629 ∣ r-1) : ¬ r ∣ n := by
  intro hrn
  exact hn.incompatible_757_47629
    (hn.predecessor_support hr hrn _ prime_757 (dvd_trans (dvd_mul_right _ _) h))
    (hn.predecessor_support hr hrn _ prime_47629 (dvd_trans (dvd_mul_left _ _) h))

/-- 偶原像若保留 p 和 m 的素因子，乘以 4m 就会迫使 8 整除最小反例。 -/
theorem LeastCounterexample.exclude_even_scaled_preimage {p e w x m : ℕ}
    (hn : LeastCounterexample (p^(e+1)*w)) (hp : p.Prime) (hw : ¬ p ∣ w)
    (hm : p-1 = 4*m) (hx : 0 < x) (he : 2 ∣ x) (hpx : p ∣ x)
    (hs : PrimeSupportLE m x) (hf : x.totient = w.totient) : False := by
  have hmpos : 0 < m := by have := hp.two_le; omega
  have hs4 : PrimeSupportLE 4 x := fun q hq h =>
    dvd_trans (hq.dvd_of_dvd_pow (show q ∣ 2^2 from h)) he
  have hmx : PrimeSupportLE (4*m) x := fun q hq h =>
    (hq.dvd_mul.mp h).elim (hs4 q hq) (hs q hq)
  have hpy : p ∣ (4*m)*x := dvd_mul_of_dvd_right hpx _
  have hpos : 0 < (4*m)*x := by positivity
  have h := hn.1.unique (Nat.mul_pos (pow_pos hp.pos e) hpos) (show
      (p^e*((4*m)*x)).totient = (p^(e+1)*w).totient by
    rw [totient_mul_of_prime_support (fun q hq h => dvd_trans (hq.dvd_of_dvd_pow h) hpy),
      totient_mul_of_prime_support hmx, hf,
      Nat.totient_mul ((hp.coprime_iff_not_dvd.mpr hw).pow_left _),
      Nat.totient_prime_pow_succ hp, hm]
    ac_rfl)
  apply hn.not_eight_dvd
  rw [← h]
  exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul (dvd_mul_right 4 m) he) _

/-- 删去单次素因子后，若其前驱除以 6 的素因子全在 7t 中，就不能成为原像。 -/
theorem LeastCounterexample.exclude_simple_six_factor {p e w q t d j : ℕ}
    (hn : LeastCounterexample (p^(e+1)*w)) (hp : p.Prime) (hw : ¬ p ∣ w)
    (hm : p-1 = 4*7^j) (hq : q.Prime) (hqpred : q-1 = 6*d)
    (ht : 0 < t) (he : 2 ∣ t) (hpt : p ∣ t) (h7 : ¬ 7 ∣ t)
    (hqt : ¬ q ∣ t) (hs : PrimeSupportLE d (7*t))
    (hf : (q*t).totient = w.totient) : False := by
  have hd : 0 < d := by have := hq.two_le; omega
  have h7x : 7 ∣ d*(7*t) := dvd_mul_of_dvd_right (dvd_mul_right 7 t) _
  apply hn.exclude_even_scaled_preimage hp hw hm (x := d*(7*t)) (by positivity)
    (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right he _) _)
    (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hpt _) _)
    (fun r hr h => dvd_trans (hr.dvd_of_dvd_pow h) h7x)
  rw [totient_mul_of_prime_support hs,
    Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 7) h7,
    ← hf, Nat.totient_mul_of_prime_of_not_dvd hq hqt, hqpred]
  ring

/-- 最小反例的函数值不能是另一个正整数函数值的四倍。 -/
theorem LeastCounterexample.not_four_times_totient {n z : ℕ}
    (hn : LeastCounterexample n) (hz : 0 < z) : n.totient ≠ 4*z.totient := by
  intro hf
  obtain ⟨v, hv, he, hφ⟩ : ∃ v : ℕ, 0 < v ∧ 2 ∣ v ∧ v.totient = z.totient := by
    by_cases h : 2 ∣ z
    · exact ⟨z, hz, h, rfl⟩
    · refine ⟨2*z, by positivity, dvd_mul_right 2 z, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd Nat.prime_two h]; simp
  have hx := hn.1.unique (show 0 < 4*v by positivity) (show (4*v).totient = n.totient by
    rw [totient_mul_of_prime_support (a := 4) (fun q hq h =>
      dvd_trans (hq.dvd_of_dvd_pow (show q ∣ 2^2 from h)) he), hφ, hf])
  exact hn.not_eight_dvd (hx ▸ Nat.mul_dvd_mul (dvd_refl 4) he)

/-- 奇数互素因子块的函数值除以二可迫使新素数整除余因子。 -/
theorem LeastCounterexample.half_block_prime {n T h t q : ℕ}
    (hn : LeastCounterexample n) (hnform : n = 4*(T*(h*t)))
    (hodd : Nat.Coprime 4 (T*(h*t))) (hcop : T.Coprime (h*t))
    (hs : PrimeSupportLE h t) (hq : q.Prime) (hpred : 2*(q-1) = T.totient*h) :
    q ∣ t := by
  by_contra hqt
  have hpos := hn.1.1
  rw [hnform] at hpos
  have ht : 0 < t := by by_contra! hz; simp [show t = 0 by omega] at hpos
  apply hn.not_four_times_totient (Nat.mul_pos hq.pos ht) _
  rw [hnform, Nat.totient_mul hodd, Nat.totient_mul hcop, totient_mul_of_prime_support hs,
    Nat.totient_mul_of_prime_of_not_dvd hq hqt, show (4 : ℕ).totient = 2 by decide]
  calc
    2*(T.totient*(h*t.totient)) = 2*(T.totient*h)*t.totient := by ring
    _ = 4*((q-1)*t.totient) := by rw [← hpred]; ring

/-- 对前驱只含 2、3、7 且被 336 整除的素数，乘数判据排除全部指数。 -/
theorem LeastCounterexample.exclude_336_family {n p m : ℕ}
    (hn : LeastCounterexample n) (hp : p.Prime) (hm : 0 < m)
    (hf : p-1 = 336*m) (hs : PrimeSupportLE m 42) : ¬ p ∣ n := by
  intro hpn
  have hcover : PrimeSupportLE (p-1) 42 := by
    rw [hf]
    intro r hr h
    rcases hr.dvd_mul.mp h with h | h
    · exact hr.dvd_of_dvd_pow (dvd_trans h (by decide : 336 ∣ 42^4))
    · exact hs r hr h
  have hd := hn.multiplier_dvd hp hpn (H := 28*m) (D := 42) (by positivity) (by decide)
    (by rw [hf, show (42 : ℕ).totient = 12 by decide]; ring) hcover
  exact hn.not_eight_dvd (dvd_trans (show 8 ∣ 28*m*42 from ⟨147*m, by ring⟩) hd)

theorem LeastCounterexample.exclude_progression_337 {n r : ℕ}
    (hn : LeastCounterexample n) (hr : r.Prime) (h : 337 ∣ r-1) : ¬ r ∣ n := by
  intro hrn
  have hp : Nat.Prime 337 := by
    apply Nat.prime_def_le_sqrt.mpr
    refine ⟨by decide, fun s hs hmax => ?_⟩
    have hb : Nat.sqrt 337 < 19 := Nat.sqrt_lt.mpr (by decide)
    have htrial : ∀ i : Fin 19, 2 ≤ i.val → ¬ i.val ∣ 337 := by decide
    exact htrial ⟨s, by omega⟩ hs
  exact hn.exclude_336_family hp (m := 1) (by decide) (by decide)
    (fun s hs h => False.elim (hs.not_dvd_one h)) (hn.predecessor_support hr hrn _ hp h)

/-- 若两个函数值的乘积是最小反例函数值的四分之一，共同因子的前驱必有遗漏。 -/
theorem LeastCounterexample.quarter_product_obstruction {n d y : ℕ}
    (hn : LeastCounterexample n) (hd : 0 < d) (hy : 0 < y)
    (hf : n.totient = 4*(d.totient*y.totient)) :
    ∃ r : ℕ, r.Prime ∧ r ∣ (d.gcd y).totient ∧ ¬ r ∣ d.lcm y := by
  by_contra! h
  have hg := Nat.totient_pos.mpr (Nat.gcd_pos_of_pos_left y hd)
  have hl := Nat.lcm_pos hd hy
  apply hn.not_four_times_totient (Nat.mul_pos hg hl)
  rw [totient_mul_of_prime_support (show PrimeSupportLE (d.gcd y).totient (d.lcm y) from h),
    phi_gcd_lcm hd, hf]

/-- 在指定的扩大素因子集合上，乘过系数的函数值有原像的充要条件。 -/
theorem scaled_support_iff {L c : ℕ} {S : Finset ℕ}
    (hL : 0 < L) (hc : 0 < c) (hp : ∀ r ∈ S, Nat.Prime r)
    (hLS : L.primeFactors ⊆ S) (hcS : c.primeFactors ⊆ S) :
    (∃ x : ℕ, 0 < x ∧ x.primeFactors = S ∧ x.totient = c*L.totient) ↔
    supportPredecessorProduct (S \ L.primeFactors) ∣ c*(L/supportRadical L.primeFactors) := by
  let K := c*(L/supportRadical L.primeFactors)
  let P := supportPredecessorProduct L.primeFactors
  let J := supportPredecessorProduct (S \ L.primeFactors)
  have hv : c*L.totient = K*P := by
    have hf : L.totient = (L/supportRadical L.primeFactors)*P :=
      Nat.totient_eq_div_primeFactors_mul L
    rw [hf, ← mul_assoc]
  have hj : J*P = supportPredecessorProduct S := Finset.prod_sdiff hLS
  have hP : 0 < P := supportPredecessorProduct_pos fun _ h => Nat.prime_of_mem_primeFactors h
  constructor
  · rintro ⟨x,hx,hxs,hxf⟩
    have hd := (admissibleSupport_primeFactors hx).2.1
    rw [hxs,hxf,hv,← hj] at hd
    exact (Nat.mul_dvd_mul_iff_left hP).mp (by simpa only [mul_comm P] using hd)
  · rintro ⟨z,hz⟩
    have he : c*L.totient = z*supportPredecessorProduct S := by
      change K = J*z at hz
      rw [hv,hz,← hj]; ring
    have hspos := supportPredecessorProduct_pos hp
    refine ⟨_, supportWitness_spec (Nat.mul_pos hc (Nat.totient_pos.mpr hL)) ⟨hp,
      by rw [he]; exact dvd_mul_left _ _, ?_⟩⟩
    rw [he,Nat.mul_div_cancel _ hspos]
    intro r hr
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hrK : r ∣ K := dvd_trans (Nat.dvd_of_mem_primeFactors hr)
      (by change z ∣ c*(L/supportRadical L.primeFactors); rw [hz]; exact dvd_mul_left z J)
    rcases hrp.dvd_mul.mp hrK with h | h
    · exact hcS (hrp.mem_primeFactors h hc.ne')
    · exact hLS (hrp.mem_primeFactors (dvd_trans h
        (Nat.div_dvd_of_dvd (Nat.prod_primeFactors_dvd L))) hL.ne')

/-- 两个函数值若相乘得到反例函数值的四分之一，扩大支持集的整除条件必定失败。 -/
theorem LeastCounterexample.quarter_support_obstruction {n d y : ℕ} {S : Finset ℕ}
    (hn : LeastCounterexample n) (hd : 0 < d) (hy : 0 < y)
    (hf : n.totient = 4*(d.totient*y.totient)) (hp : ∀ r ∈ S, Nat.Prime r)
    (hlS : (d.lcm y).primeFactors ⊆ S) (hgS : (d.gcd y).totient.primeFactors ⊆ S) :
    ¬ supportPredecessorProduct (S \ (d.lcm y).primeFactors) ∣
      (d.gcd y).totient*((d.lcm y)/supportRadical (d.lcm y).primeFactors) := by
  intro h
  obtain ⟨x,hx,_,hφ⟩ := (scaled_support_iff (Nat.lcm_pos hd hy)
    (Nat.totient_pos.mpr (Nat.gcd_pos_of_pos_left y hd)) hp hlS hgS).mpr h
  rw [phi_gcd_lcm hd] at hφ
  exact hn.not_four_times_totient hx (by rw [hφ,hf])

private theorem insert_seven {L : ℕ} (hL : 0 < L) (h36 : 36 ∣ L) :
    ∃ v : ℕ, 0 < v ∧ 42 ∣ v ∧ PrimeSupportLE L v ∧ v.totient = L.totient := by
  obtain ⟨k,rfl⟩ := h36
  have hk : 0 < k := by omega
  by_cases h7 : 7 ∣ 6*k
  · refine ⟨36*k,hL,?_,fun _ _ h => h,rfl⟩
    have h6 : 6 ∣ 36*k := ⟨6*k, by ring⟩
    exact (by decide : Nat.Coprime 6 7).mul_dvd_of_dvd_of_dvd h6
      (dvd_trans h7 ⟨6, by ring⟩)
  · refine ⟨42*k,by positivity,dvd_mul_right _ _,?_,?_⟩
    · intro r hr h
      have h6k : 6*k ∣ 42*k := ⟨7,by ring⟩
      rw [show 36*k = 6*(6*k) by ring] at h
      exact dvd_trans ((hr.dvd_mul.mp h).elim (fun h => dvd_mul_of_dvd_left h k) id) h6k
    · rw [show 42*k = 7*(6*k) by ring, Nat.totient_mul_of_prime_of_not_dvd
        (by decide : Nat.Prime 7) h7, show 36*k = 6*(6*k) by ring,
        totient_mul_of_prime_support (show PrimeSupportLE 6 (6*k) from
          fun _ _ h => dvd_mul_of_dvd_left h k)]

/-- 同时删去前驱涉及 2、3、7 且被四整除的素数幂后，36 的倍数中只有一个原像。 -/
theorem LeastCounterexample.stripped_group_unique_on_36 {Q w b : ℕ}
    (hn : LeastCounterexample (Q*w)) (hc : Q.Coprime w)
    (hQ : ∀ p : ℕ, p.Prime → p ∣ Q → 4 ∣ p-1 ∧ PrimeSupportLE (p-1) 42)
    (hb : 0 < b) (h36 : 36 ∣ b) (hf : b.totient = w.totient) : b = w := by
  have hpos := Nat.pos_of_mul_pos_right hn.1.1
  by_cases hcop : Q.Coprime b
  · apply Nat.eq_of_mul_eq_mul_left hpos
    apply hn.1.unique (Nat.mul_pos hpos hb)
    rw [Nat.totient_mul hcop,Nat.totient_mul hc,hf]
  · obtain ⟨p,hp,hpQ,hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
    let g := Q.gcd b
    let L := Q.lcm b
    have hg : 0 < g := Nat.gcd_pos_of_pos_left b hpos
    have hd : 4 ∣ g.totient := dvd_trans (hQ p hp hpQ).1 (by
      rw [← Nat.totient_prime hp]; exact Nat.totient_dvd_of_dvd (Nat.dvd_gcd hpQ hpb))
    obtain ⟨c,hc4⟩ := hd
    have hφg := Nat.totient_pos.mpr hg
    have hcpos : 0 < c := by omega
    obtain ⟨v,hv,h42,hLv,hφv⟩ := insert_seven (Nat.lcm_pos hpos hb)
      (dvd_trans h36 (Nat.dvd_lcm_right Q b))
    have hs : PrimeSupportLE c v := by
      intro r hr hrc
      by_cases hrg : r ∣ g
      · exact hLv r hr (dvd_trans hrg (dvd_trans (Nat.gcd_dvd_left Q b) (Nat.dvd_lcm_left Q b)))
      · obtain ⟨u,a,hga,_,hu,ha⟩ := exists_coprime_split_totient_avoid hr hg hrg
        have hrφ : r ∣ g.totient := hc4 ▸ dvd_mul_of_dvd_right hrc 4
        have hu1 : u ≠ 1 := by rintro rfl; exact ha (by simpa [hga] using hrφ)
        obtain ⟨s,hsp,hsu⟩ := Nat.exists_prime_and_dvd hu1
        have hsg : s ∣ g := hga ▸ dvd_mul_of_dvd_left hsu a
        exact dvd_trans ((hQ s hsp (dvd_trans hsg (Nat.gcd_dvd_left Q b))).2 r hr
          (hu s hsp hsu)) h42
    exfalso
    apply hn.not_four_times_totient (Nat.mul_pos hcpos hv)
    rw [totient_mul_of_prime_support hs,hφv,Nat.totient_mul hc,← hf,
      ← phi_gcd_lcm hpos,show (Q.gcd b).totient = 4*c from hc4,mul_assoc]

/-- 同时删去所选素数幂、4 及 3 的完整幂后，奇数余因子恰有两个同值原像。 -/
theorem LeastCounterexample.stripped_group_odd_fiber {Q w t z k : ℕ}
    (hn : LeastCounterexample (Q*w)) (hc : Q.Coprime w)
    (hQ : ∀ p : ℕ, p.Prime → p ∣ Q → 4 ∣ p-1 ∧ PrimeSupportLE (p-1) 42)
    (hw : w = 4*(3^(k+2)*t)) (ht : Odd t) (h3t : ¬ 3 ∣ t) :
    z.totient = t.totient ↔ z = t ∨ z = 2*t := by
  have h3 : Nat.Prime 3 := by decide
  have hodd : Odd (3^(k+2)*t) := (by decide : Odd 3).pow.mul ht
  have hφw : w.totient = 4*3^(k+1)*t.totient := by
    rw [hw,Nat.totient_mul (((Nat.prime_two.coprime_iff_not_dvd.mpr
      hodd.not_two_dvd_nat).pow_left 2) : Nat.Coprime 4 _),
      Nat.totient_mul ((h3.coprime_iff_not_dvd.mpr h3t).pow_left _),
      Nat.totient_prime_pow_succ h3 (k+1),show (4 : ℕ).totient = 2 by decide]; ring
  constructor
  · intro hf
    have hwpos := Nat.pos_of_mul_pos_left hn.1.1
    have htp : 0 < t := by by_contra! h; simp [hw,show t = 0 by omega] at hwpos
    have hz := Nat.totient_pos.mp (hf ▸ Nat.totient_pos.mpr htp)
    obtain ⟨v,hv,h2,hφ,hvz⟩ : ∃ v : ℕ, 0 < v ∧ 2 ∣ v ∧ v.totient = t.totient ∧
        (v = z ∨ v = 2*z) := by
      by_cases h : 2 ∣ z
      · exact ⟨z,hz,h,hf,Or.inl rfl⟩
      · exact ⟨2*z,by positivity,dvd_mul_right 2 z,by
            rw [Nat.totient_mul_of_prime_of_not_dvd Nat.prime_two h,hf]; simp,Or.inr rfl⟩
    by_cases h3v : 3 ∣ v
    · have h9 : 9 ∣ 3^(k+1)*v := Nat.mul_dvd_mul
          (dvd_pow_self 3 (Nat.succ_ne_zero k)) h3v
      have he := hn.stripped_group_unique_on_36 hc hQ (b := (4*3^(k+1))*v)
        (by positivity) (by rw [mul_assoc]; exact Nat.mul_dvd_mul (dvd_refl 4) h9) (by
          rw [totient_mul_of_prime_support,hφ,hφw]
          intro r hr h
          rcases hr.dvd_mul.mp h with h | h
          · exact dvd_trans (hr.dvd_of_dvd_pow (show r ∣ 2^2 from h)) h2
          · exact dvd_trans (hr.dvd_of_dvd_pow h) h3v)
      have h8 : 8 ∣ w := by
        rw [← he,mul_assoc]
        exact Nat.mul_dvd_mul (dvd_refl 4) (dvd_mul_of_dvd_right h2 _)
      exact (hn.not_eight_dvd (dvd_mul_of_dvd_right h8 Q)).elim
    · have hv3 : ¬ 3 ∣ 2*v := h3.not_dvd_mul (by decide) h3v
      have he := hn.stripped_group_unique_on_36 hc hQ (b := 3^(k+2)*(2*v))
        (by positivity) (by
          have hd := Nat.mul_dvd_mul (show 9 ∣ 3^(k+2) from ⟨3^k, by rw [pow_add]; ring⟩)
            (Nat.mul_dvd_mul (dvd_refl 2) h2)
          exact hd) (by
          rw [Nat.totient_mul ((h3.coprime_iff_not_dvd.mpr hv3).pow_left _),
            Nat.totient_prime_pow_succ h3 (k+1),
            Nat.totient_mul_of_prime_of_dvd Nat.prime_two h2,hφ,hφw]; ring)
      rw [hw,show 4*(3^(k+2)*t) = 3^(k+2)*(4*t) by ring] at he
      have := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3^(k+2)) he
      rcases hvz with h | h <;> omega
  · rintro (rfl | rfl)
    · rfl
    · exact Nat.totient_two_mul_of_odd ht

/-- 函数值能统一乘以 m，且输出总是输入的倍数。 -/
def DivisibleTotientMultiplier (m : ℕ) : Prop :=
  ∀ b : ℕ, 0 < b → ∃ y : ℕ, 0 < y ∧ b ∣ y ∧ y.totient = m*b.totient

theorem divisibleMultiplier_one : DivisibleTotientMultiplier 1 :=
  fun b hb => ⟨b,hb,dvd_refl _,by simp⟩

/-- 已有素因子按其幂放大；缺少该素数时先加入完整素数幂。 -/
theorem divisibleMultiplier_prime_step {q h : ℕ} (hq : q.Prime) (a : ℕ)
    (hs : DivisibleTotientMultiplier h) (hr : DivisibleTotientMultiplier (h*(q-1))) :
    DivisibleTotientMultiplier ((h*(q-1))*q^a) := by
  intro b hb
  by_cases hqb : q ∣ b
  · obtain ⟨y,hy,hd,hφ⟩ := hr (q^a*b) (Nat.mul_pos (pow_pos hq.pos _) hb)
    refine ⟨y,hy,dvd_trans (dvd_mul_left b _) hd,?_⟩
    rw [hφ,totient_mul_of_prime_support (show PrimeSupportLE (q^a) b from
      fun s hp hv => dvd_trans (hp.dvd_of_dvd_pow hv) hqb)]
    ring
  · obtain ⟨y,hy,hd,hφ⟩ := hs (q^(a+1)*b) (Nat.mul_pos (pow_pos hq.pos _) hb)
    refine ⟨y,hy,dvd_trans (dvd_mul_left b _) hd,?_⟩
    rw [hφ,Nat.totient_mul ((hq.coprime_iff_not_dvd.mpr hqb).pow_left _),
      Nat.totient_prime_pow_succ hq]
    ring

theorem LeastCounterexample.exclude_four_multiplier_prime {n p m : ℕ}
    (hn : LeastCounterexample n) (hp : p.Prime) (hm : DivisibleTotientMultiplier m)
    (he : p-1 = 4*m) : ¬ p ∣ n := by
  intro hpn
  apply hn.not_eight_dvd
  apply hn.inherits_prime_scale hp hpn
  intro b hb
  obtain ⟨v,hv,h2,hφ⟩ : ∃ v : ℕ, 0 < v ∧ 2 ∣ v ∧ v.totient = b.totient := by
    by_cases h : 2 ∣ b
    · exact ⟨b,hb,h,rfl⟩
    · exact ⟨2*b,by positivity,dvd_mul_right _ _,by
        rw [Nat.totient_mul_of_prime_of_not_dvd Nat.prime_two h]; simp⟩
  obtain ⟨y,hy,hvy,hfy⟩ := hm v hv
  have hey := dvd_trans h2 hvy
  refine ⟨4*y,by positivity,Nat.mul_dvd_mul (dvd_refl 4) hey,?_⟩
  rw [totient_mul_of_prime_support (a := 4) (fun q hq h =>
    dvd_trans (hq.dvd_of_dvd_pow (show q ∣ 2^2 from h)) hey),hfy,hφ,he,mul_assoc]

theorem divisibleMultiplier_3612 : DivisibleTotientMultiplier 3612 := by
  have twoPow (j : ℕ) : DivisibleTotientMultiplier (2^j) := by
    simpa using divisibleMultiplier_prime_step Nat.prime_two j divisibleMultiplier_one
      (show DivisibleTotientMultiplier (1*(2-1)) from divisibleMultiplier_one)
  have h2 : DivisibleTotientMultiplier 2 := twoPow 1
  have h12 : DivisibleTotientMultiplier 12 :=
    divisibleMultiplier_prime_step (q := 3) (h := 2) (by decide) 1 h2 (twoPow 2)
  have h84 : DivisibleTotientMultiplier 84 :=
    divisibleMultiplier_prime_step (q := 7) (h := 2) (by decide) 1 h2 h12
  exact divisibleMultiplier_prime_step (q := 43) (h := 2) (by decide) 1 h2 h84

private theorem prime_14449 : Nat.Prime 14449 := by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨by decide, fun s hs hmax => ?_⟩
  have hb : Nat.sqrt 14449 < 121 := Nat.sqrt_lt.mpr (by decide)
  have htrial : ∀ i : Fin 121, 2 ≤ i.val → ¬ i.val ∣ 14449 := by decide
  exact htrial ⟨s,by omega⟩ hs

theorem LeastCounterexample.not_14449_dvd {n : ℕ} (hn : LeastCounterexample n) :
    ¬ 14449 ∣ n :=
  hn.exclude_four_multiplier_prime prime_14449 divisibleMultiplier_3612 (by decide)

/-- 当 q-1 的平方是乘数时，4(q-1)+1 的出现迫使 q 同时出现。 -/
theorem LeastCounterexample.prime_of_square_multiplier {n p q m : ℕ}
    (hn : LeastCounterexample n) (hp : p.Prime) (hq : q.Prime)
    (hpform : p-1 = 4*m) (hqform : q-1 = m)
    (hm : DivisibleTotientMultiplier (m*m)) (hpn : p ∣ n) : q ∣ n := by
  by_contra hqn
  have hpq : p ≠ q := by have := hq.two_le; omega
  obtain ⟨k,w,hw,hnw⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.1.1.ne' p hp.ne_one
  cases k with
  | zero => exact hw (by simpa [hnw] using hpn)
  | succ k =>
    have hwp := Nat.pos_of_mul_pos_left (hnw ▸ hn.1.1)
    have hlt : w < n := by
      rw [hnw]; simpa using Nat.mul_lt_mul_of_pos_right
        (one_lt_pow' hp.one_lt (Nat.succ_ne_zero k)) hwp
    have hmate : HasMate w := by
      by_contra h; exact (not_le_of_gt hlt) (hn.2 w ⟨hwp,h⟩)
    obtain ⟨b,hb,hne,hφ⟩ := hmate
    have hpb : p ∣ b := by
      by_contra h
      have he := hn.1.unique (Nat.mul_pos (pow_pos hp.pos (k+1)) hb) (show
          (p^(k+1)*b).totient = n.totient by
        rw [hnw,Nat.totient_mul ((hp.coprime_iff_not_dvd.mpr hw).pow_left _),
          Nat.totient_mul ((hp.coprime_iff_not_dvd.mpr h).pow_left _),hφ])
      rw [hnw] at he
      exact hne (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) he)
    obtain ⟨y,hy,hpy,hyφ⟩ : ∃ y : ℕ, 0 < y ∧ p ∣ y ∧ y.totient = m*b.totient := by
      by_cases hqb : q ∣ b
      · obtain ⟨t,rfl⟩ := hqb
        have ht := Nat.pos_of_mul_pos_left hb
        have hqt : ¬ q ∣ t := by
          intro h
          apply hqn
          apply hn.totient_support q hq
          apply dvd_trans _ (Nat.totient_dvd_of_dvd (show w ∣ n from hnw ▸ dvd_mul_left _ _))
          rw [← hφ,Nat.totient_mul_of_prime_of_dvd hq h]; exact dvd_mul_right _ _
        have hpt := (hp.dvd_mul.mp hpb).resolve_left (fun h =>
          hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h))
        obtain ⟨y,hy,hty,hyφ⟩ := hm t ht
        exact ⟨y,hy,dvd_trans hpt hty,by
          rw [hyφ,Nat.totient_mul_of_prime_of_not_dvd hq hqt,hqform,mul_assoc]⟩
      · exact ⟨q*b,Nat.mul_pos hq.pos hb,dvd_mul_of_dvd_right hpb _,by
          rw [Nat.totient_mul_of_prime_of_not_dvd hq hqb,hqform]⟩
    apply hn.not_four_times_totient (Nat.mul_pos (pow_pos hp.pos k) hy)
    rw [hnw,Nat.totient_mul ((hp.coprime_iff_not_dvd.mpr hw).pow_left _),
      Nat.totient_prime_pow_succ hp,hpform,
      totient_mul_of_prime_support (show PrimeSupportLE (p^k) y from
        fun r hr h => dvd_trans (hr.dvd_of_dvd_pow h) hpy),hyφ,hφ]
    ring

/-- 乘数的实现只允许增加整除 m 的素因子。 -/
def SupportedTotientMultiplier (m : ℕ) : Prop :=
  ∀ b : ℕ, 0 < b → ∃ k : ℕ, 0 < k ∧ PrimeSupportLE k m ∧
    (k*b).totient = m*b.totient

theorem supportedMultiplier_one : SupportedTotientMultiplier 1 := by
  intro b _
  exact ⟨1,by decide,fun _ _ h => h,by simp⟩

theorem supportedMultiplier_prime_step {q h : ℕ} (hq : q.Prime) (a : ℕ)
    (ha : 0 < a) (hs : SupportedTotientMultiplier h)
    (hr : SupportedTotientMultiplier (h*(q-1))) :
    SupportedTotientMultiplier ((h*(q-1))*q^a) := by
  intro b hb
  have hqm : q ∣ (h*(q-1))*q^a :=
    dvd_mul_of_dvd_right (dvd_pow_self q ha.ne') _
  have hd : h*(q-1) ∣ (h*(q-1))*q^a := dvd_mul_right _ _
  by_cases hqb : q ∣ b
  · obtain ⟨j,hj,hjs,hjf⟩ := hr _ (Nat.mul_pos (pow_pos hq.pos a) hb)
    refine ⟨j*q^a,Nat.mul_pos hj (pow_pos hq.pos _),?_,?_⟩
    · intro r hp h
      exact (hp.dvd_mul.mp h).elim (fun x => dvd_trans (hjs r hp x) hd)
        (fun x => dvd_trans (hp.dvd_of_dvd_pow x) hqm)
    · rw [mul_assoc,hjf,totient_mul_of_prime_support (show PrimeSupportLE (q^a) b from
        fun r hp hv => dvd_trans (hp.dvd_of_dvd_pow hv) hqb)]; ring
  · obtain ⟨j,hj,hjs,hjf⟩ := hs _ (Nat.mul_pos (pow_pos hq.pos (a+1)) hb)
    refine ⟨j*q^(a+1),Nat.mul_pos hj (pow_pos hq.pos _),?_,?_⟩
    · intro r hp h
      exact (hp.dvd_mul.mp h).elim (fun x => dvd_trans (hjs r hp x)
        (dvd_trans (dvd_mul_right _ _) hd)) (fun x => dvd_trans (hp.dvd_of_dvd_pow x) hqm)
    · rw [mul_assoc,hjf,Nat.totient_mul ((hq.coprime_iff_not_dvd.mpr hqb).pow_left _),
        Nat.totient_prime_pow_succ hq]; ring

theorem LeastCounterexample.prime_iff_supported_ratio {d y p : ℕ}
    (hn : LeastCounterexample (d*y)) (hp : p.Prime) (hpd : ¬ p ∣ d)
    (hdy : d.Coprime y) (hmy : (p-1).Coprime y) (hm : SupportedTotientMultiplier (p-1)) :
    p ∣ d*y ↔ ∃ z : ℕ, z ∣ d ∧ d.totient = (p-1)*z.totient := by
  have hd := Nat.pos_of_mul_pos_right hn.1.1
  have hy := Nat.pos_of_mul_pos_left hn.1.1
  constructor
  · intro hpn
    have hpy := (hp.dvd_mul.mp hpn).resolve_left hpd
    obtain ⟨e,v,hpv,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hy.ne' p hp.ne_one
    cases e with
    | zero => exact (hpv (by simpa [he] using hpy)).elim
    | succ e =>
      have hv := Nat.pos_of_mul_pos_left (he ▸ hy)
      have hvy : v ∣ y := he ▸ dvd_mul_left _ _
      have hpvy : p*v ∣ y := by rw [he,pow_succ]; exact ⟨p^e,by ring⟩
      have hnform : d*y = p^(e+1)*(d*v) := by rw [he]; ring
      have hsmall : d*v < d*y := by
        rw [hnform]; simpa using Nat.mul_lt_mul_of_pos_right
          (one_lt_pow' hp.one_lt (Nat.succ_ne_zero e)) (Nat.mul_pos hd hv)
      have hmate : HasMate (d*v) := by
        by_contra h; exact (not_le_of_gt hsmall) (hn.2 _ ⟨Nat.mul_pos hd hv,h⟩)
      obtain ⟨b,hb,hne,hf⟩ := hmate
      have hw := hp.not_dvd_mul hpd hpv
      have hpb : p ∣ b := by
        by_contra h
        have H := hn.1.unique (Nat.mul_pos (pow_pos hp.pos (e+1)) hb) (show
            (p^(e+1)*b).totient = (d*y).totient by
          rw [hnform,Nat.totient_mul ((hp.coprime_iff_not_dvd.mpr h).pow_left _),
            Nat.totient_mul ((hp.coprime_iff_not_dvd.mpr hw).pow_left _),hf])
        rw [hnform] at H
        exact hne (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) H)
      obtain ⟨k,hk,hks,hkf⟩ := hm b hb
      have H := hn.1.unique (Nat.mul_pos (pow_pos hp.pos e) (Nat.mul_pos hk hb)) (show
          (p^e*(k*b)).totient = (d*y).totient by
        rw [hnform,totient_mul_of_prime_support (show PrimeSupportLE (p^e) (k*b) from
          fun r hr h => dvd_trans (hr.dvd_of_dvd_pow h) (dvd_mul_of_dvd_right hpb _)),
          hkf,hf,Nat.totient_mul ((hp.coprime_iff_not_dvd.mpr hw).pow_left _),
          Nat.totient_prime_pow_succ hp,mul_assoc])
      rw [hnform,pow_succ,mul_assoc] at H
      have hkb := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos e) H
      have hcop : (p*v).Coprime k := by
        by_contra h
        obtain ⟨r,hr,h1,h2⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
        exact (Nat.Prime.not_coprime_iff_dvd.mpr
          ⟨r,hr,hks r hr h2,dvd_trans h1 hpvy⟩) hmy
      have hfactor : p*v*d = k*b := by rw [hkb]; ring
      obtain ⟨z,hz⟩ := hcop.dvd_of_dvd_mul_left (hfactor ▸ dvd_mul_right (p*v) d)
      have hdz : d = k*z := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp.pos hv) (by
        rw [hfactor,hz]; ring)
      have hzd : z ∣ d := hdz ▸ dvd_mul_left z k
      refine ⟨z,hzd,Nat.eq_of_mul_eq_mul_right (Nat.totient_pos.mpr hv) ?_⟩
      have hc := (hdy.coprime_dvd_left hzd).coprime_dvd_right hvy
      rw [hz,show p*v*z = p*(z*v) by ring,Nat.totient_mul_of_prime_of_not_dvd hp
        (hp.not_dvd_mul (fun h => hpd (dvd_trans h hzd)) hpv),
        Nat.totient_mul hc,Nat.totient_mul (hdy.coprime_dvd_right hvy)] at hf
      simpa only [mul_assoc] using hf.symm
  · rintro ⟨z,hzd,hz⟩
    by_contra hpn
    have hpy : ¬ p ∣ y := fun h => hpn (dvd_mul_of_dvd_right h d)
    have h := hn.1.unique (Nat.mul_pos hp.pos (Nat.mul_pos (Nat.pos_of_dvd_of_pos hzd hd) hy))
      (show (p*(z*y)).totient = (d*y).totient by
        rw [Nat.totient_mul_of_prime_of_not_dvd hp
          (hp.not_dvd_mul (fun h => hpd (dvd_trans h hzd)) hpy),
          Nat.totient_mul (hdy.coprime_dvd_left hzd),Nat.totient_mul hdy,hz]; ring)
    exact hpn (h ▸ dvd_mul_right p (z*y))

private theorem generated_of_radical_multiple {n d R : ℕ} (hn : Counterexample n)
    (hd : d*R ∣ n) (hs : PrimeSupportLE d R) (hp : (1+d).Prime) : 1+d ∣ n := by
  obtain ⟨t,ht⟩ := hd
  apply hn.generated_prime_dvd (d := 1) (e := d) (t := R*t)
  · rw [ht]; ring
  · simp
  · exact fun q hq h => dvd_mul_of_dvd_left (hs q hq h) _
  · simp
  · exact hp

private theorem forced_small_squares {n : ℕ} (hn : LeastCounterexample n) :
    42^2 ∣ n ∧ 43^2 ∣ n := by
  have h3 : 3 ∣ n := generated_of_radical_multiple hn.1 (d := 2) (R := 2)
    hn.1.four_dvd (fun _ _ h => h) (by decide)
  have h36 := (by decide : Nat.Coprime 4 9).mul_dvd_of_dvd_of_dvd hn.1.four_dvd
    (hn.prime_square_dvd (by decide : Nat.Prime 3) h3)
  have h7 : 7 ∣ n := generated_of_radical_multiple hn.1 (d := 6) (R := 6)
    h36 (fun _ _ h => h) (by decide)
  have h42 := (by decide : Nat.Coprime 36 49).mul_dvd_of_dvd_of_dvd h36
    (hn.prime_square_dvd (by decide : Nat.Prime 7) h7)
  have h43 : 43 ∣ n := generated_of_radical_multiple hn.1 (d := 42) (R := 42)
    h42 (fun _ _ h => h) (by decide)
  exact ⟨h42,hn.prime_square_dvd (by decide) h43⟩

private theorem prime_by_small_divisors {p m : ℕ} (hp : 2 ≤ p) (hb : p < m*m)
    (ht : ∀ i : Fin m, 2 ≤ i.val → ¬ i.val ∣ p) : p.Prime := by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨hp,fun r hr hmax => ?_⟩
  have hs : Nat.sqrt p < m := Nat.sqrt_lt.mpr (by simpa [pow_two] using hb)
  exact ht ⟨r,by omega⟩ hr

set_option maxRecDepth 4096 in
private theorem prime_77659 : Nat.Prime 77659 :=
  prime_by_small_divisors (m := 279) (by decide) (by decide) (by decide)

theorem LeastCounterexample.detect_43_cube {n : ℕ} (hn : LeastCounterexample n) :
    77659 ∣ n ↔ 43^3 ∣ n := by
  constructor
  · intro hpn
    apply hn.inherits_prime_scale prime_77659 hpn
    intro b hb
    by_cases h : 43 ∣ b
    · have h2 : DivisibleTotientMultiplier 2 := by
        simpa using divisibleMultiplier_prime_step Nat.prime_two 1 divisibleMultiplier_one
          (show DivisibleTotientMultiplier (1*(2-1)) from divisibleMultiplier_one)
      have h6 : DivisibleTotientMultiplier 6 :=
        divisibleMultiplier_prime_step (q := 3) (h := 1) (by decide) 1 divisibleMultiplier_one h2
      have h42 : DivisibleTotientMultiplier 42 :=
        divisibleMultiplier_prime_step (q := 7) (h := 1) (by decide) 1 divisibleMultiplier_one h6
      obtain ⟨y,hy,hd,hφ⟩ := h42 (43^2*b) (by positivity)
      refine ⟨y,hy,dvd_trans (Nat.mul_dvd_mul (dvd_refl (43^2)) h) hd,?_⟩
      rw [hφ,totient_mul_of_prime_support (show PrimeSupportLE (43^2) b from
        fun r hr hpow => dvd_trans (hr.dvd_of_dvd_pow hpow) h),← mul_assoc]
      rfl
    · refine ⟨43^3*b,by positivity,dvd_mul_right _ _,?_⟩
      rw [Nat.totient_mul (((by decide : Nat.Prime 43).coprime_iff_not_dvd.mpr h).pow_left _),
        Nat.totient_prime_pow_succ (by decide : Nat.Prime 43) 2]
      norm_num
  · intro h
    have hd := (by decide : Nat.Coprime (42^2) (43^3)).mul_dvd_of_dvd_of_dvd
      (forced_small_squares hn).1 h
    have hprod : (42*43^2)*(42*43) = 42^2*43^3 := by ring
    have hprime : Nat.Prime (1+42*43^2) := by norm_num only [Nat.reducePow,Nat.reduceMul,Nat.reduceAdd]; exact prime_77659
    have hu := generated_of_radical_multiple hn.1 (d := 42*43^2) (R := 42*43)
      (hprod.symm ▸ hd)
      (fun r hr h => hr.dvd_of_dvd_pow (dvd_trans h (by decide : 42*43^2 ∣ (42*43)^2)))
      hprime
    norm_num only [Nat.reducePow,Nat.reduceMul,Nat.reduceAdd] at hu
    exact hu

theorem LeastCounterexample.dvd_3613_or_77659 {n : ℕ} (hn : LeastCounterexample n) :
    3613 ∣ n ∨ 77659 ∣ n := by
  by_cases h : 43^3 ∣ n
  · exact Or.inr (hn.detect_43_cube.mpr h)
  left
  obtain ⟨w,hw⟩ := (forced_small_squares hn).2
  have h43w : ¬ 43 ∣ w := fun h43 => h (hw ▸ Nat.mul_dvd_mul (dvd_refl (43^2)) h43)
  have h4w := (by decide : Nat.Coprime 4 (43^2)).dvd_of_dvd_mul_left
    (hw ▸ hn.1.four_dvd)
  obtain ⟨v,hv⟩ := h4w
  apply hn.1.generated_prime_dvd (d := 43^2) (e := 2) (t := 2*v)
  · rw [hw,hv]; ring
  · rw [show 2*(2*v) = w by omega]
    exact ((by decide : Nat.Prime 43).coprime_iff_not_dvd.mpr h43w).pow_left _
  · exact fun q _ h => dvd_mul_of_dvd_left h v
  · rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 43) 1]; decide
  · exact prime_by_small_divisors (m := 61) (by decide) (by decide) (by decide)

private theorem LeastCounterexample.exists_stripped_core {p s w : ℕ}
    (hn : LeastCounterexample (p^(s+1)*w)) (hp : p.Prime) (hw : ¬ p ∣ w) :
    ∃ r c : ℕ, 0 < c ∧ ¬ p ∣ c ∧ w.totient = p^r*(p-1)*c.totient := by
  have hwp := Nat.pos_of_mul_pos_left hn.1.1
  have hlt : w < p^(s+1)*w := by
    simpa using Nat.mul_lt_mul_of_pos_right (one_lt_pow' hp.one_lt (Nat.succ_ne_zero s)) hwp
  have hm : HasMate w := by
    by_contra h; exact (not_le_of_gt hlt) (hn.2 w ⟨hwp,h⟩)
  obtain ⟨b,hb,hne,hbφ⟩ := hm
  have hpb : p ∣ b := by
    by_contra h
    have H := hn.1.unique (Nat.mul_pos (pow_pos hp.pos (s+1)) hb) (show
        (p^(s+1)*b).totient = (p^(s+1)*w).totient by
      rw [Nat.totient_mul ((hp.coprime_iff_not_dvd.mpr h).pow_left _),
        Nat.totient_mul ((hp.coprime_iff_not_dvd.mpr hw).pow_left _),hbφ])
    exact hne (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) H)
  obtain ⟨j,c,hpc,hbform⟩ := Nat.exists_eq_pow_mul_and_not_dvd hb.ne' p hp.ne_one
  cases j with
  | zero => exact (hpc (by simpa [hbform] using hpb)).elim
  | succ r =>
    have hc := Nat.pos_of_mul_pos_left (hbform ▸ hb)
    rw [hbform,Nat.totient_mul ((hp.coprime_iff_not_dvd.mpr hpc).pow_left _),
      Nat.totient_prime_pow_succ hp] at hbφ
    exact ⟨r,c,hc,hpc,hbφ.symm⟩

/-- 对同一个 c，各指数层的候选素数同时整除 c。 -/
theorem Counterexample.stripped_prime_window {p s w r c i d h : ℕ}
    (hn : Counterexample (p^(s+1)*w)) (hp : p.Prime) (hw : ¬ p ∣ w)
    (hc : 0 < c) (hpc : ¬ p ∣ c) (hf₀ : w.totient = p^r*(p-1)*c.totient)
    (hi : 0 < i) (his : i ≤ s) (hdh : p-1 = d*h) (hu : SupportedTotientMultiplier h)
    (hq : (1+d*p^(r+i)).Prime) : 1+d*p^(r+i) ∣ c := by
    by_contra hqc
    let q := 1+d*p^(r+i)
    have hpos : 0 < d*h := by have := hp.two_le; omega
    have hd := Nat.pos_of_mul_pos_right hpos
    have hdiv := dvd_pow_self p (show r+i ≠ 0 by omega)
    have hpd : p ∣ d*p^(r+i) := dvd_mul_of_dvd_right hdiv _
    have hpq : ¬ p ∣ q := by
      intro H
      exact hp.not_dvd_one (by simpa [q] using Nat.dvd_sub H hpd)
    have hqp : p < q := by
      have := Nat.le_of_dvd (Nat.mul_pos hd (pow_pos hp.pos _)) hpd
      dsimp [q]; omega
    have hhdiv : h ∣ p-1 := hdh ▸ dvd_mul_left _ _
    have hph : ¬ p ∣ h := by
      intro H
      have := Nat.le_of_dvd (show 0 < p-1 by have := hp.two_le; omega) (dvd_trans H hhdiv)
      omega
    have hqh : ¬ q ∣ h := by
      intro H
      have := Nat.le_of_dvd (show 0 < p-1 by have := hp.two_le; omega) (dvd_trans H hhdiv)
      omega
    obtain ⟨k,hk,hks,hkφ⟩ := hu c hc
    have hpz := hp.not_dvd_mul hpq (hp.not_dvd_mul (fun v => hph (hks p hp v)) hpc)
    have hqz := hq.not_dvd_mul (fun v => hqh (hks q hq v)) hqc
    have hf : (q*(k*c)).totient = p^i*w.totient := by
      rw [Nat.totient_mul_of_prime_of_not_dvd hq hqz,hkφ,hf₀,
        show q-1 = d*p^(r+i) by dsimp [q]; omega,hdh,pow_add]
      ring
    have hx := hn.unique (Nat.mul_pos (pow_pos hp.pos (s-i+1))
      (Nat.mul_pos hq.pos (Nat.mul_pos hk hc))) (show
        (p^(s-i+1)*(q*(k*c))).totient = (p^(s+1)*w).totient by
      rw [Nat.totient_mul ((hp.coprime_iff_not_dvd.mpr hpz).pow_left _),
        Nat.totient_mul ((hp.coprime_iff_not_dvd.mpr hw).pow_left _),
        Nat.totient_prime_pow_succ hp,Nat.totient_prime_pow_succ hp,hf,
        show p^s = p^(s-i)*p^i by rw [← pow_add,Nat.sub_add_cancel his]]
      ring)
    rw [show p^(s+1) = p^(s-i+1)*p^i by rw [← pow_add]; congr 1; omega,mul_assoc] at hx
    exact hpz (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) hx ▸
      dvd_mul_of_dvd_left (dvd_pow_self p hi.ne') w)

/-- 在最上层不需乘回 p，可以使用平方前驱的约数。 -/
theorem Counterexample.top_window_prime_dvd {p s w r c d h : ℕ}
    (hn : Counterexample (p^(s+1)*w)) (hp : p.Prime) (hs : 0 < s)
    (hw : ¬ p ∣ w) (hc : 0 < c) (hpc : ¬ p ∣ c)
    (hf : w.totient = p^r*(p-1)*c.totient)
    (he : (p-1)^2 = d*h) (hu : SupportedTotientMultiplier h)
    (hq : (1+d*p^(r+s)).Prime) : 1+d*p^(r+s) ∣ c := by
  by_contra hqc
  let q := 1+d*p^(r+s)
  have hpred : 0 < p-1 := by have := hp.two_le; omega
  have hd := Nat.pos_of_mul_pos_right (he ▸ (pow_pos hpred 2))
  have hpd : p ∣ d*p^(r+s) := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _
  have hpq : ¬ p ∣ q := fun H => hp.not_dvd_one (by simpa [q] using Nat.dvd_sub H hpd)
  have hqp : p < q := by
    have := Nat.le_of_dvd (Nat.mul_pos hd (pow_pos hp.pos _)) hpd
    dsimp [q]; omega
  obtain ⟨k,hk,hks,hkφ⟩ := hu c hc
  have hhdiv : h ∣ (p-1)^2 := he ▸ dvd_mul_left _ _
  have hclear {v : ℕ} (hv : v.Prime) (hle : p ≤ v) : ¬ v ∣ k := by
    intro H
    have hvd := hv.dvd_of_dvd_pow (dvd_trans (hks v hv H) hhdiv)
    have := Nat.le_of_dvd hpred hvd
    omega
  have hz := hq.not_dvd_mul (hclear hq hqp.le) hqc
  have H := hn.unique (Nat.mul_pos hq.pos (Nat.mul_pos hk hc)) (show
      (q*(k*c)).totient = (p^(s+1)*w).totient by
    rw [Nat.totient_mul_of_prime_of_not_dvd hq hz,hkφ,
      show q-1 = d*p^(r+s) by dsimp [q]; omega,
      Nat.totient_mul ((hp.coprime_iff_not_dvd.mpr hw).pow_left _),
      Nat.totient_prime_pow_succ hp,hf,pow_add]
    calc
      d*(p^r*p^s)*(h*c.totient) = (d*h)*(p^r*p^s)*c.totient := by ring
      _ = _ := by rw [← he]; ring)
  have hh : p ∣ q*(k*c) := H ▸ dvd_mul_of_dvd_left (dvd_pow_self p (Nat.succ_ne_zero s)) _
  exact hp.not_dvd_mul hpq (hp.not_dvd_mul (hclear hp le_rfl) hpc) hh

/-- 取最大的指数 r 后，c 的任何互素因子都不能通过乘数再向 r 转移一个正幂。 -/
theorem LeastCounterexample.maximal_stripped_core {p s w : ℕ}
    (hn : LeastCounterexample (p^(s+1)*w)) (hp : p.Prime) (hw : ¬ p ∣ w) :
    ∃ r c : ℕ, 0 < c ∧ ¬ p ∣ c ∧ w.totient = p^r*(p-1)*c.totient ∧
      ∀ t u j d : ℕ, c = t*u → t.Coprime u → 0 < j → t.totient = p^j*d →
        ¬ p ∣ d → ¬ SupportedTotientMultiplier d := by
  classical
  let P (a : ℕ) := ∃ c : ℕ, 0 < c ∧ ¬ p ∣ c ∧ w.totient = p^a*(p-1)*c.totient
  have hwφ := Nat.totient_pos.mpr (Nat.pos_of_mul_pos_left hn.1.1)
  have bound {a : ℕ} (ha : P a) : a ≤ w.totient := by
    obtain ⟨c,_,_,hf⟩ := ha
    have hpow : a < p^a := Nat.lt_pow_self hp.one_lt
    exact hpow.le.trans (Nat.le_of_dvd hwφ ⟨(p-1)*c.totient, by simpa [mul_assoc] using hf⟩)
  obtain ⟨a,ha⟩ := hn.exists_stripped_core hp hw
  let r := Nat.findGreatest P w.totient
  obtain ⟨c,hc,hpc,hf⟩ : P r := Nat.findGreatest_spec (bound ha) ha
  refine ⟨r,c,hc,hpc,hf,?_⟩
  intro t u j d htu hcop hj ht hpd hu
  have hupos := Nat.pos_of_mul_pos_left (htu ▸ hc)
  obtain ⟨k,hk,hks,hkφ⟩ := hu u hupos
  have hpu : ¬ p ∣ u := fun H => hpc (htu ▸ dvd_mul_of_dvd_right H t)
  have H : P (r+j) := by
    refine ⟨k*u,Nat.mul_pos hk hupos,hp.not_dvd_mul (fun H => hpd (hks p hp H)) hpu,?_⟩
    rw [hf,htu,Nat.totient_mul hcop,ht,hkφ,pow_add]; ring
  have hle : r+j ≤ r := Nat.le_findGreatest (bound H) H
  omega

/-- 对 c 的任一约数 t，若其函数值可转移一个正幂，则 t 中某素数的平方同时整除 c 和最小反例。 -/
theorem LeastCounterexample.stripped_block_prime_square {p s w : ℕ}
    (hn : LeastCounterexample (p^(s+1)*w)) (hp : p.Prime) (hw : ¬ p ∣ w) :
    ∃ r c : ℕ, 0 < c ∧ ¬ p ∣ c ∧ w.totient = p^r*(p-1)*c.totient ∧
      ∀ t j d : ℕ, t ∣ c → 0 < j → t.totient = p^j*d → ¬ p ∣ d →
        SupportedTotientMultiplier d → ∃ q : ℕ, q.Prime ∧ q ∣ t ∧ q^2 ∣ c ∧ q^2 ∣ p^(s+1)*w := by
  obtain ⟨r,c,hc,hpc,hf,hmax⟩ := hn.maximal_stripped_core hp hw
  refine ⟨r,c,hc,hpc,hf,?_⟩
  intro t j d htc hj he hpd hd
  obtain ⟨u,hu⟩ := htc
  have hnc : ¬ t.Coprime u := fun H => hmax t u j d hu H hj he hpd hd
  obtain ⟨q,hq,hqt,hqu⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
  have hsq : q^2 ∣ c := by rw [hu,pow_two]; exact Nat.mul_dvd_mul hqt hqu
  have hqφ : q ∣ c.totient := by
    apply dvd_trans _ (Nat.totient_dvd_of_dvd hsq)
    rw [Nat.totient_prime_pow_succ hq 1,pow_one]; exact dvd_mul_right _ _
  refine ⟨q,hq,hqt,hsq,hn.prime_square_dvd_of_dvd_totient hq ?_⟩
  apply dvd_trans _ (Nat.totient_dvd_of_dvd (dvd_mul_left w (p^(s+1))))
  rw [hf]; exact dvd_mul_of_dvd_right hqφ _

/-- 一组候选素数的乘积若能补足函数值，则其中至少一个必须整除 c。 -/
theorem Counterexample.top_block_not_coprime {p s w r c x h : ℕ}
    (hn : Counterexample (p^(s+1)*w)) (hp : p.Prime) (hw : ¬ p ∣ w)
    (hc : 0 < c) (hpc : ¬ p ∣ c) (hf : w.totient = p^r*(p-1)*c.totient)
    (hx : 0 < x) (hpx : ¬ p ∣ x) (hph : ¬ p ∣ h) (hxh : x.Coprime h)
    (hu : SupportedTotientMultiplier h) (he : x.totient*h = p^(r+s)*(p-1)^2) :
    ¬ x.Coprime c := by
  intro hxc
  obtain ⟨k,hk,hks,hkφ⟩ := hu c hc
  have hxk : x.Coprime k := by
    by_contra H
    obtain ⟨q,hq,hqx,hqk⟩ := Nat.Prime.not_coprime_iff_dvd.mp H
    exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,hqx,hks q hq hqk⟩ hxh
  have H := hn.unique (Nat.mul_pos hx (Nat.mul_pos hk hc)) (show
      (x*(k*c)).totient = (p^(s+1)*w).totient by
    rw [Nat.totient_mul (Nat.coprime_mul_iff_right.mpr ⟨hxk,hxc⟩),hkφ,
      ← mul_assoc,he,Nat.totient_mul ((hp.coprime_iff_not_dvd.mpr hw).pow_left _),
      Nat.totient_prime_pow_succ hp,hf,pow_add]; ring)
  have hd : p ∣ x*(k*c) := H ▸ dvd_mul_of_dvd_left (dvd_pow_self p (Nat.succ_ne_zero s)) _
  exact hp.not_dvd_mul hpx (hp.not_dvd_mul (fun H => hph (hks p hp H)) hpc) hd

set_option maxRecDepth 4096 in
theorem LeastCounterexample.alternatives_127 {s w : ℕ}
    (hn : LeastCounterexample (127^(s+2)*w)) (hw : ¬ 127 ∣ w) :
    37339^2 ∣ 127^(s+2)*w ∨ 870967^2 ∣ 127^(s+2)*w ∨
      ∃ y : ℕ, 127 ∣ y ∧ (127^(s+2)*w).totient = 127^4*126*y.totient := by
  have hp : Nat.Prime 127 := by decide
  have ha : Nat.Prime 37339 := prime_by_small_divisors (m := 194) (by decide) (by decide) (by decide)
  have hb : Nat.Prime 870967 := prime_by_small_divisors (m := 934) (by decide) (by decide) (by decide)
  have u2 : SupportedTotientMultiplier 2 := supportedMultiplier_prime_step Nat.prime_two 1
    (by decide) supportedMultiplier_one supportedMultiplier_one
  have u6 : SupportedTotientMultiplier 6 := supportedMultiplier_prime_step (by decide : Nat.Prime 3)
    1 (by decide) supportedMultiplier_one u2
  have u54 : SupportedTotientMultiplier 54 := supportedMultiplier_prime_step (by decide : Nat.Prime 3)
    3 (by decide) supportedMultiplier_one u2
  have u294 : SupportedTotientMultiplier 294 := supportedMultiplier_prime_step (by decide : Nat.Prime 7)
    2 (by decide) supportedMultiplier_one u6
  obtain ⟨r,c,hc,hpc,hf,hblock⟩ := hn.stripped_block_prime_square hp hw
  have lift {q j d : ℕ} (hq : q.Prime) (hd : q ∣ c) (hj : 0 < j)
      (he : q-1 = 127^j*d) (hpd : ¬ 127 ∣ d) (hu : SupportedTotientMultiplier d) :
      q^2 ∣ 127^(s+2)*w := by
    obtain ⟨v,hv,hvq,_,hvn⟩ := hblock q j d hd hj ((Nat.totient_prime hq).trans he) hpd hu
    rwa [(Nat.prime_dvd_prime_iff_eq hv hq).mp hvq] at hvn
  by_cases hac : 37339 ∣ c
  · exact Or.inl (lift (j := 1) ha hac (by decide) (by decide) (by decide) u294)
  by_cases hbc : 870967 ∣ c
  · exact Or.inr (Or.inl (lift (j := 2) hb hbc (by decide) (by decide) (by decide) u54))
  have block := @Counterexample.top_block_not_coprime 127 (s+1) w r c
  have hA := ha.coprime_iff_not_dvd.mpr hac
  have hB := hb.coprime_iff_not_dvd.mpr hbc
  have bound : 4 ≤ r+(s+1) := by
    by_contra H
    have cases : r+(s+1)=1 ∨ r+(s+1)=2 ∨ r+(s+1)=3 := by omega
    rcases cases with he | he | he
    · exact @block 37339 54 hn.1 hp hw hc hpc hf (by decide) (by decide) (by decide)
        (by decide) u54 (by rw [Nat.totient_prime ha,he]; decide) hA
    · exact @block 870967 294 hn.1 hp hw hc hpc hf (by decide) (by decide) (by decide)
        (by decide) u294 (by rw [Nat.totient_prime hb,he]; decide) hB
    · exact @block (37339*870967) 1 hn.1 hp hw hc hpc hf (by decide) (by decide) (by decide)
        (by decide) supportedMultiplier_one (by rw [Nat.totient_mul (by decide : Nat.Coprime 37339 870967),
          Nat.totient_prime ha,Nat.totient_prime hb,he]; decide) (Nat.coprime_mul_iff_left.mpr ⟨hA,hB⟩)
  right; right
  let t := r+(s+1)-4
  have ht : r+(s+1) = 4+t := by dsimp [t]; omega
  refine ⟨127^(t+1)*c,dvd_mul_of_dvd_left (dvd_pow_self 127 (Nat.succ_ne_zero t)) _,?_⟩
  rw [Nat.totient_mul ((hp.coprime_iff_not_dvd.mpr hw).pow_left _),Nat.totient_prime_pow_succ hp,
    hf,Nat.totient_mul ((hp.coprime_iff_not_dvd.mpr hpc).pow_left _),Nat.totient_prime_pow_succ hp]
  calc
    _ = 127^(r+(s+1))*((127-1)^2*c.totient) := by rw [pow_add]; ring
    _ = _ := by rw [ht,pow_add]; ring

end Carmichael

#print axioms Carmichael.scaledPreimage_spec
#print axioms Carmichael.Counterexample.stripped_fiber_iff
#print axioms Carmichael.LeastCounterexample.multiplier_dvd
#print axioms Carmichael.LeastCounterexample.not_eight_dvd
#print axioms Carmichael.LeastCounterexample.prime_iff_local_divisor_ratio
#print axioms Carmichael.LeastCounterexample.not_seventythree_dvd
#print axioms Carmichael.Counterexample.closed_block_fiber
#print axioms Carmichael.LeastCounterexample.upper_tail_fiber
#print axioms Carmichael.Counterexample.weighted_block_fiber
#print axioms Carmichael.LeastCounterexample.second_divisor_in_layer
#print axioms Carmichael.Counterexample.three_gap
#print axioms Carmichael.Counterexample.three_double_fiber
#print axioms Carmichael.LeastCounterexample.inherits_prime_scale
#print axioms Carmichael.LeastCounterexample.four_three_prime_iff
#print axioms Carmichael.LeastCounterexample.two_three_prime_iff
#print axioms Carmichael.LeastCounterexample.thirteen_iff_not_nineteen
#print axioms Carmichael.LeastCounterexample.odd_unitary_marker
#print axioms Carmichael.LeastCounterexample.exclude_marker_of_simple_factor
#print axioms Carmichael.LeastCounterexample.not_8233_dvd
#print axioms Carmichael.LeastCounterexample.incompatible_757_47629
#print axioms Carmichael.LeastCounterexample.exclude_progression_757_47629
#print axioms Carmichael.LeastCounterexample.exclude_even_scaled_preimage
#print axioms Carmichael.LeastCounterexample.exclude_simple_six_factor
#print axioms Carmichael.LeastCounterexample.not_four_times_totient
#print axioms Carmichael.LeastCounterexample.half_block_prime
#print axioms Carmichael.LeastCounterexample.exclude_336_family
#print axioms Carmichael.LeastCounterexample.exclude_progression_337
#print axioms Carmichael.LeastCounterexample.quarter_product_obstruction
#print axioms Carmichael.scaled_support_iff
#print axioms Carmichael.LeastCounterexample.quarter_support_obstruction
#print axioms Carmichael.LeastCounterexample.stripped_group_unique_on_36
#print axioms Carmichael.LeastCounterexample.stripped_group_odd_fiber
#print axioms Carmichael.divisibleMultiplier_prime_step
#print axioms Carmichael.divisibleMultiplier_3612
#print axioms Carmichael.LeastCounterexample.not_14449_dvd
#print axioms Carmichael.LeastCounterexample.prime_of_square_multiplier
#print axioms Carmichael.supportedMultiplier_prime_step
#print axioms Carmichael.LeastCounterexample.prime_iff_supported_ratio
#print axioms Carmichael.LeastCounterexample.detect_43_cube
#print axioms Carmichael.LeastCounterexample.dvd_3613_or_77659
#print axioms Carmichael.Counterexample.stripped_prime_window
#print axioms Carmichael.Counterexample.top_window_prime_dvd
#print axioms Carmichael.LeastCounterexample.maximal_stripped_core
#print axioms Carmichael.LeastCounterexample.stripped_block_prime_square
#print axioms Carmichael.Counterexample.top_block_not_coprime
#print axioms Carmichael.LeastCounterexample.alternatives_127
