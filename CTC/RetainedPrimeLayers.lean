import CTC.Basic
import Mathlib.Data.Nat.Factorization.Basic

namespace Carmichael

/-- 正原像中不被 p 整除的部分。 -/
def FreePreimage (p m c : ℕ) : Prop := 0 < c ∧ ¬ p ∣ c ∧ c.totient = m

private theorem block_phi {p c : ℕ} (hp : p.Prime) (hc : ¬ p ∣ c) (r : ℕ) :
    (p ^ (r + 1) * c).totient = (p - 1) * (p ^ r * c.totient) := by
  rw [Nat.totient_mul ((hp.coprime_iff_not_dvd.mpr hc).pow_left _),
    Nat.totient_prime_pow_succ hp]
  ring

private theorem split_exponents {p k s a b : ℕ} (hp : p.Prime) (hb : ¬ p ∣ b)
    (h : p ^ k * a = p ^ s * b) : k ≤ s ∧ a = p ^ (s - k) * b := by
  have hle : k ≤ s := by
    by_contra! hl
    have hk : k = s + (k - s) := by omega
    have hpos : 0 < k - s := by omega
    have hh : p ^ (k - s) * a = b := by
      apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos s)
      rw [← mul_assoc, ← pow_add, ← hk, h]
    exact hb (hh ▸ dvd_mul_of_dvd_left (dvd_pow_self p hpos.ne') a)
  refine ⟨hle, Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos k) ?_⟩
  rw [← mul_assoc, ← pow_add, show k + (s - k) = s by omega]
  exact h

/-- 按原像中 p 的精确指数，分解所有仍含 p 的原像。 -/
theorem retained_fiber_iff {p t s b : ℕ} (hp : p.Prime) (hpt : ¬ p ∣ t)
    (hpf : ¬ p ∣ t.totient) :
    (0 < b ∧ p ∣ b ∧ b.totient = (p ^ (s + 1) * t).totient) ↔
      ∃ i ≤ s, ∃ c, FreePreimage p (p ^ i * t.totient) c ∧
        b = p ^ (s - i + 1) * c := by
  have hpred : 0 < p - 1 := by have := hp.two_le; omega
  constructor
  · rintro ⟨hb, hpb, hphi⟩
    obtain ⟨k, c, hc, heq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hb.ne' p hp.ne_one
    cases k with
    | zero => exact (hc (by simpa [heq] using hpb)).elim
    | succ k =>
      rw [heq, block_phi hp hc, block_phi hp hpt] at hphi
      obtain ⟨hle, hf⟩ := split_exponents hp hpf (Nat.eq_of_mul_eq_mul_left hpred hphi)
      have hsub : s - (s - k) = k := by omega
      exact ⟨s - k, by omega, c, ⟨Nat.pos_of_mul_pos_left (heq ▸ hb), hc, hf⟩,
        by simpa [hsub] using heq⟩
  · rintro ⟨i, hi, c, ⟨hc, hpc, hphi⟩, rfl⟩
    refine ⟨Nat.mul_pos (pow_pos hp.pos _) hc,
      dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) c, ?_⟩
    rw [block_phi hp hpc, block_phi hp hpt, hphi, ← mul_assoc (p ^ (s - i)),
      ← pow_add, show s - i + i = s by omega]

/-- 存在一个无 p 原像，就能为从 i+1 起的每个指数写出一个仍含 p 的不同原像。 -/
theorem hasMate_of_free_layer {p t i s c : ℕ} (hp : p.Prime) (hpt : ¬ p ∣ t)
    (hpf : ¬ p ∣ t.totient) (hi : i ≤ s) (hc : FreePreimage p (p ^ i * t.totient) c)
    (hne : i ≠ 0 ∨ c ≠ t) : HasMate (p ^ (s + 1) * t) := by
  let b := p ^ (s - i + 1) * c
  obtain ⟨hb, _, hphi⟩ := (retained_fiber_iff hp hpt hpf (b := b)).2 ⟨i, hi, c, hc, rfl⟩
  refine ⟨b, hb, ?_, hphi⟩
  intro heq
  have hcval : c = p ^ i * t := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos (s - i + 1))
    change b = _
    rw [heq, ← mul_assoc, ← pow_add, show s - i + 1 + i = s + 1 by omega]
  by_cases hz : i = 0
  · exact (hne.resolve_left (not_not.mpr hz)) (by simpa [hz] using hcval)
  · exact hc.2.1 (hcval ▸ dvd_mul_of_dvd_left (dvd_pow_self p hz) t)

theorem counterexample_iff_free_layers {p t s : ℕ} (hp : p.Prime) (ht : 0 < t)
    (hpt : ¬ p ∣ t) (hpf : ¬ p ∣ t.totient) :
    Counterexample (p ^ (s + 1) * t) ↔
      (¬ ∃ b, FreePreimage p (p ^ s * ((p - 1) * t.totient)) b) ∧
      (∀ i ≤ s, ∀ c, FreePreimage p (p ^ i * t.totient) c → i = 0 ∧ c = t) := by
  have hnphi : (p ^ (s + 1) * t).totient = p ^ s * ((p - 1) * t.totient) := by
    rw [block_phi hp hpt]; ring
  constructor
  · intro hn
    constructor
    · rintro ⟨b, hb, hpb, hf⟩
      have heq := hn.unique hb (hf.trans hnphi.symm)
      exact hpb (heq ▸ dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) t)
    · intro i hi c hc
      by_contra! h
      have hne : i ≠ 0 ∨ c ≠ t := by by_cases hz : i = 0 <;> tauto
      exact hn.2 (hasMate_of_free_layer hp hpt hpf hi hc hne)
  · rintro ⟨hempty, hlayers⟩
    refine ⟨Nat.mul_pos (pow_pos hp.pos _) ht, ?_⟩
    rintro ⟨b, hb, hne, hf⟩
    by_cases hpb : p ∣ b
    · obtain ⟨i, hi, c, hc, heq⟩ := (retained_fiber_iff hp hpt hpf).1 ⟨hb, hpb, hf⟩
      obtain ⟨rfl, rfl⟩ := hlayers i hi c hc
      exact hne (by simpa using heq)
    · exact hempty ⟨b, hb, hpb, hf.trans hnphi⟩

/-- 当 11² 整除 n 时，23 缺席便能构造第二个原像。 -/
theorem hasMate_of_eleven_square {n : ℕ} (hn : 0 < n) (h11 : 121 ∣ n) (h23 : ¬ 23 ∣ n) :
    HasMate n := by
  by_cases h4 : 4 ∣ n
  · have hd : 4 * 121 ∣ n := (by decide : Nat.Coprime 4 121).mul_dvd_of_dvd_of_dvd h4 h11
    obtain ⟨u, rfl⟩ := hd
    let a := 22 * u
    have heq : 4 * 121 * u = 22 * a := by dsimp [a]; ring
    have ha : 0 < a := Nat.pos_of_mul_pos_left (heq ▸ hn)
    have hqa : ¬ 23 ∣ a := fun h => h23 (heq ▸ dvd_mul_of_dvd_right h 22)
    rw [heq]
    refine ⟨23 * a, by omega, by omega, ?_⟩
    rw [Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 23) hqa,
      totient_mul_of_prime_support (fun q _ h => dvd_mul_of_dvd_left h u : ∀ q : ℕ, q.Prime → q ∣ 22 → q ∣ a)]
  · exact hasMate_of_not_four_dvd hn h4

end Carmichael

#print axioms Carmichael.retained_fiber_iff
#print axioms Carmichael.hasMate_of_free_layer
#print axioms Carmichael.counterexample_iff_free_layers
#print axioms Carmichael.hasMate_of_eleven_square
