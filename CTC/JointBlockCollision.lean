import CTC.MinimalCounterexample

namespace Carmichael

private theorem stripped_mate_prime {p k w b : ℕ}
    (hn : Counterexample (p^(k+1)*w)) (hp : p.Prime) (hw : ¬ p ∣ w)
    (hb : 0 < b) (hne : b ≠ w) (hf : b.totient = w.totient) : p ∣ b := by
  by_contra hpb
  have heq := hn.unique (Nat.mul_pos (pow_pos hp.pos (k+1)) hb) (show
      (p^(k+1)*b).totient = (p^(k+1)*w).totient by
    rw [Nat.totient_mul ((hp.coprime_iff_not_dvd.mpr hpb).pow_left _),
      Nat.totient_mul ((hp.coprime_iff_not_dvd.mpr hw).pow_left _), hf])
  exact hne (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) heq)

/-- Every alternative preimage of the stripped cofactor meets each block
with the prescribed totient and a prime factor of multiplicity one. -/
theorem LeastCounterexample.stripped_mate_meets_block {p k w b B h r : ℕ}
    (hn : LeastCounterexample (p^(k+1)*w)) (hp : p.Prime) (hw : ¬ p ∣ w)
    (hb : 0 < b) (hne : b ≠ w) (hf : b.totient = w.totient)
    (hh : h ≤ k) (hB : B.totient = p^h*(p-1))
    (hr : r.Prime) (hrB : r ∣ B) (hr2 : ¬ r^2 ∣ B) : ¬ B.Coprime b := by
  intro hcop
  have hpb := stripped_mate_prime hn.1 hp hw hb hne hf
  have hpos : 0 < B := Nat.pos_of_ne_zero (fun z => hr2 (z ▸ dvd_zero _))
  have hBp := hcop.coprime_dvd_right hpb
  have hrest : B.Coprime (p^(k-h)*b) :=
    Nat.coprime_mul_iff_right.mpr ⟨hBp.pow_right _, hcop⟩
  have hscale : (p^(k-h)*b).totient = p^(k-h)*b.totient :=
    totient_mul_of_prime_support fun s hs hd =>
      dvd_trans (hs.dvd_of_dvd_pow hd) hpb
  have hphi : (B*(p^(k-h)*b)).totient = (p^(k+1)*w).totient := by
    rw [Nat.totient_mul hrest, Nat.totient_mul ((hp.coprime_iff_not_dvd.mpr hw).pow_left _),
      Nat.totient_prime_pow_succ hp, hscale, hB, hf]
    calc
      p^h*(p-1)*(p^(k-h)*w.totient) = p^(h+(k-h))*(p-1)*w.totient := by rw [pow_add]; ring
      _ = _ := by rw [show h+(k-h) = k by omega]
  have heq := hn.1.unique (Nat.mul_pos hpos (Nat.mul_pos (pow_pos hp.pos _) hb)) hphi
  have hrn : r ∣ p^(k+1)*w := heq ▸ dvd_mul_of_dvd_left hrB _
  have hsq := hn.prime_square_dvd hr hrn
  rw [← heq] at hsq
  exact hr2 (((hrest.coprime_dvd_left hrB).pow_left 2).dvd_of_dvd_mul_right hsq)

/-- Two coprime blocks force one prime from each in the same stripped mate.
Their predecessors and the predecessor of p divide the totient jointly. -/
theorem LeastCounterexample.two_block_divisors {p k w A B i j r s : ℕ}
    (hn : LeastCounterexample (p^(k+1)*w)) (hp : p.Prime) (hw : ¬ p ∣ w)
    (hAB : A.Coprime B) (hpAB : ¬ p ∣ A*B)
    (hi : i ≤ k) (hA : A.totient = p^i*(p-1)) (hr : r.Prime) (hra : r ∣ A) (hr2 : ¬ r^2 ∣ A)
    (hj : j ≤ k) (hB : B.totient = p^j*(p-1)) (hs : s.Prime) (hsb : s ∣ B) (hs2 : ¬ s^2 ∣ B) :
    ∃ u v : ℕ, u.Prime ∧ u ∣ A ∧ v.Prime ∧ v ∣ B ∧
      (p-1)*(u-1)*(v-1) ∣ w.totient := by
  have hwp := Nat.pos_of_mul_pos_left hn.1.1
  have hm : HasMate w := by
    by_contra h
    have hlt : w < p^(k+1)*w := by
      simpa using Nat.mul_lt_mul_of_pos_right (one_lt_pow' hp.one_lt (Nat.succ_ne_zero k)) hwp
    exact (not_le_of_gt hlt) (hn.2 w ⟨hwp,h⟩)
  obtain ⟨b, hb, hne, hf⟩ := hm
  have hpb := stripped_mate_prime hn.1 hp hw hb hne hf
  obtain ⟨u, hu, huA, hub⟩ := Nat.Prime.not_coprime_iff_dvd.mp
    (hn.stripped_mate_meets_block hp hw hb hne hf hi hA hr hra hr2)
  obtain ⟨v, hv, hvB, hvb⟩ := Nat.Prime.not_coprime_iff_dvd.mp
    (hn.stripped_mate_meets_block hp hw hb hne hf hj hB hs hsb hs2)
  have huv := (hAB.coprime_dvd_left huA).coprime_dvd_right hvB
  have hpu := hp.coprime_iff_not_dvd.mpr
    (fun h => hpAB (dvd_mul_of_dvd_left (dvd_trans h huA) B))
  have hpv := hp.coprime_iff_not_dvd.mpr
    (fun h => hpAB (dvd_mul_of_dvd_right (dvd_trans h hvB) A))
  have hpuv := Nat.coprime_mul_iff_left.mpr ⟨hpv,huv⟩
  have hd := hpuv.mul_dvd_of_dvd_of_dvd (hpu.mul_dvd_of_dvd_of_dvd hpb hub) hvb
  refine ⟨u,v,hu,huA,hv,hvB,?_⟩
  simpa [Nat.totient_mul hpuv, Nat.totient_mul hpu, Nat.totient_prime hp,
    Nat.totient_prime hu, Nat.totient_prime hv, hf] using Nat.totient_dvd_of_dvd hd

private theorem prime_of_trial_bound {a m : ℕ} (ha : 2 ≤ a)
    (hb : a < m*m) (h : ∀ s : Fin m, 2 ≤ s.val → ¬ s.val ∣ a) : a.Prime := by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨ha, fun s hs hmax => ?_⟩
  have hlt : Nat.sqrt a < m := Nat.sqrt_lt.mpr (by simpa [pow_two] using hb)
  exact h ⟨s, by omega⟩ hs

set_option maxRecDepth 8192 in
/-- Two factorizations of the same totient force simultaneous divisibility
in the cofactor of the full power of 1873. -/
theorem LeastCounterexample.two_blocks_1873 {k w : ℕ}
    (hn : LeastCounterexample (1873^(k+1)*w)) (hk : 2 ≤ k) (hw : ¬ 1873 ∣ w) :
    1872*1873^2*216 ∣ w.totient ∨ 1872*1873^2*312 ∣ w.totient := by
  have hp : Nat.Prime 1873 := prime_of_trial_bound (m := 44) (by decide) (by decide) (by decide)
  have h1 : Nat.Prime 11239 := prime_of_trial_bound (m := 107) (by decide) (by decide) (by decide)
  have h2 : Nat.Prime 584377 := prime_of_trial_bound (m := 765) (by decide) (by decide) (by decide)
  have h3 : Nat.Prime 67429 := prime_of_trial_bound (m := 260) (by decide) (by decide) (by decide)
  have h4 : Nat.Prime 97397 := prime_of_trial_bound (m := 313) (by decide) (by decide) (by decide)
  have hphiA : (11239*584377 : ℕ).totient = 1873^2*(1873-1) := by
    rw [Nat.totient_mul (by decide : Nat.Coprime 11239 584377),
      Nat.totient_prime h1, Nat.totient_prime h2]; decide
  have hphiB : (67429*97397 : ℕ).totient = 1873^2*(1873-1) := by
    rw [Nat.totient_mul (by decide : Nat.Coprime 67429 97397),
      Nat.totient_prime h3, Nat.totient_prime h4]; decide
  obtain ⟨u,v,hu,huA,hv,hvB,hd⟩ := hn.two_block_divisors hp hw
    (by decide : Nat.Coprime (11239*584377) (67429*97397)) (by decide)
    hk hphiA h1 (dvd_mul_right _ _) (by decide) hk hphiB h3 (dvd_mul_right _ _) (by decide)
  have hu' : u = 11239 ∨ u = 584377 := (hu.dvd_mul.mp huA).imp
    (Nat.prime_dvd_prime_iff_eq hu h1).mp (Nat.prime_dvd_prime_iff_eq hu h2).mp
  have hv' : v = 67429 ∨ v = 97397 := (hv.dvd_mul.mp hvB).imp
    (Nat.prime_dvd_prime_iff_eq hv h3).mp (Nat.prime_dvd_prime_iff_eq hv h4).mp
  rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
  · exact Or.inl (dvd_trans (by decide) hd)
  · exact Or.inr (dvd_trans (by decide) hd)
  · exact Or.inl (dvd_trans (by decide) hd)
  · exact Or.inr (dvd_trans (by decide) hd)

end Carmichael

#print axioms Carmichael.LeastCounterexample.stripped_mate_meets_block
#print axioms Carmichael.LeastCounterexample.two_block_divisors
#print axioms Carmichael.LeastCounterexample.two_blocks_1873
