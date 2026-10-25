import CTC.OddFiber

namespace Carmichael

/-!
If `p - 1` is a sufficiently high power of two, a counterexample at
`4 * (p ^ (e + 1) * y)` descends to one at `4 * y`.  The proof lifts an
arbitrary mate of the smaller number.  When the mate is divisible by `p`,
the lifted mate is chosen to have an extra factor of `2`, so that it cannot
be the original number.
-/
theorem Counterexample.descend_fermat
    {p t e y : ℕ}
    (hp : p.Prime) (ht : 2 ≤ t) (hpt : p - 1 = 2 ^ t)
    (hypos : 0 < y) (hyodd : Odd y) (hpny : ¬ p ∣ y)
    (hN : Counterexample (4 * (p ^ (e + 1) * y))) :
    Counterexample (4 * y) := by
  have hpne2 : p ≠ 2 := by
    intro hp2
    subst p
    have hpow : 4 ≤ 2 ^ t := by
      calc
        4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ t := by
          exact Nat.pow_le_pow_right (by norm_num) ht
    omega

  have hpodd : Odd p := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    intro hp2
    have hpeq : p = 2 := by
      exact (((Nat.dvd_prime hp).mp hp2).resolve_left (by norm_num)).symm
    exact hpne2 hpeq

  have hp4y : ¬ p ∣ 4 * y := by
    intro hp4y'
    rcases hp.dvd_mul.mp hp4y' with hp4 | hpy
    · have hp2pow : p ∣ 2 ^ 2 := by simpa using hp4
      have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow hp2pow
      have hpeq : p = 2 :=
        ((Nat.dvd_prime Nat.prime_two).mp hp2).resolve_left hp.ne_one
      exact hpne2 hpeq
    · exact hpny hpy

  have hphi_scale : ∀ z : ℕ, ¬ p ∣ z →
      (p ^ (e + 1) * z).totient = 2 ^ t * p ^ e * z.totient := by
    intro z hpz
    rw [Nat.totient_mul (hp.coprime_pow_of_not_dvd hpz).symm,
      Nat.totient_prime_pow hp (by omega), hpt]
    simp only [Nat.add_sub_cancel]
    ring

  have hphi_pe_mul : ∀ {b : ℕ}, p ∣ b →
      (p ^ e * b).totient = p ^ e * b.totient := by
    intro b hpb
    apply totient_mul_of_prime_support
    intro q hq hqpe
    exact dvd_trans (hq.dvd_of_dvd_pow hqpe) hpb

  have hphiN : (4 * (p ^ (e + 1) * y)).totient =
      2 ^ t * p ^ e * (4 * y).totient := by
    rw [show 4 * (p ^ (e + 1) * y) = p ^ (e + 1) * (4 * y) by ring]
    exact hphi_scale (4 * y) hp4y

  have hqodd : Odd (p ^ (e + 1) * y) := by
    exact (hpodd.pow).mul hyodd

  have h8N : ¬ 8 ∣ 4 * (p ^ (e + 1) * y) := by
    intro h8
    obtain ⟨k, hk⟩ := h8
    have h2 : 2 ∣ p ^ (e + 1) * y := by
      refine ⟨k, ?_⟩
      omega
    exact hqodd.not_two_dvd_nat h2

  refine ⟨Nat.mul_pos (by norm_num) hypos, ?_⟩
  intro hm
  obtain ⟨b, hbpos, hbne, hbphi⟩ := hm
  apply hN.2
  by_cases hpnb : p ∣ b
  · have hphi_pb : (p ^ e * b).totient = p ^ e * b.totient :=
      hphi_pe_mul hpnb
    by_cases hbo : Odd b
    · have hpebodd : Odd (p ^ e * b) := (hpodd.pow).mul hbo
      let x := 2 ^ (t + 1) * (p ^ e * b)
      have hxpos : 0 < x := by
        dsimp [x]
        exact Nat.mul_pos (pow_pos (by omega) _) 
          (Nat.mul_pos (pow_pos hp.pos _) hbpos)
      have hxphi : x.totient = (4 * (p ^ (e + 1) * y)).totient := by
        dsimp [x]
        calc
          (2 ^ (t + 1) * (p ^ e * b)).totient =
              2 ^ ((t + 1) - 1) * (p ^ e * b).totient :=
            totient_two_pow_mul_odd_pos (by omega) hpebodd
          _ = 2 ^ t * (p ^ e * b).totient := by
            congr 2
          _ = 2 ^ t * p ^ e * b.totient := by rw [hphi_pb]; ring
          _ = 2 ^ t * p ^ e * (4 * y).totient := by rw [hbphi]
          _ = (4 * (p ^ (e + 1) * y)).totient := hphiN.symm
      have hx8 : 8 ∣ x := by
        dsimp [x]
        have hexp : t + 1 = 3 + (t - 2) := by omega
        refine ⟨2 ^ (t - 2) * (p ^ e * b), ?_⟩
        calc
          2 ^ (t + 1) * (p ^ e * b) =
              (2 ^ 3 * 2 ^ (t - 2)) * (p ^ e * b) := by
            rw [hexp, pow_add]
          _ = 8 * (2 ^ (t - 2) * (p ^ e * b)) := by
            norm_num
            ring
      refine ⟨x, hxpos, ?_, hxphi⟩
      intro hxeq
      apply h8N
      rw [← hxeq]
      exact hx8
    · have hbeven : Even b := Nat.not_odd_iff_even.mp hbo
      let x := 2 ^ t * (p ^ e * b)
      have h2support : ∀ q : ℕ, q.Prime → q ∣ 2 ^ t →
          q ∣ p ^ e * b := by
        intro q hq hqpow
        have hq2 : q ∣ 2 := hq.dvd_of_dvd_pow hqpow
        have hqeq : q = 2 :=
          ((Nat.dvd_prime Nat.prime_two).mp hq2).resolve_left hq.ne_one
        subst q
        exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp hbeven) (p ^ e)
      have hxpos : 0 < x := by
        dsimp [x]
        exact Nat.mul_pos (pow_pos (by omega) _) 
          (Nat.mul_pos (pow_pos hp.pos _) hbpos)
      have hxphi : x.totient = (4 * (p ^ (e + 1) * y)).totient := by
        dsimp [x]
        calc
          (2 ^ t * (p ^ e * b)).totient =
              2 ^ t * (p ^ e * b).totient :=
            totient_mul_of_prime_support h2support
          _ = 2 ^ t * p ^ e * b.totient := by rw [hphi_pb]; ring
          _ = 2 ^ t * p ^ e * (4 * y).totient := by rw [hbphi]
          _ = (4 * (p ^ (e + 1) * y)).totient := hphiN.symm
      have hx8 : 8 ∣ x := by
        dsimp [x]
        obtain ⟨u, hu⟩ := even_iff_two_dvd.mp hbeven
        have hexp : t = 2 + (t - 2) := by omega
        have hpows : 2 ^ t = 2 ^ 2 * 2 ^ (t - 2) := by
          calc
            2 ^ t = 2 ^ (2 + (t - 2)) := by congr 1
            _ = 2 ^ 2 * 2 ^ (t - 2) := by rw [pow_add]
        refine ⟨2 ^ (t - 2) * p ^ e * u, ?_⟩
        calc
          2 ^ t * (p ^ e * b) =
              (2 ^ 2 * 2 ^ (t - 2)) * (p ^ e * (2 * u)) := by
                rw [hpows, hu]
          _ = 8 * (2 ^ (t - 2) * p ^ e * u) := by
            norm_num
            ring
      refine ⟨x, hxpos, ?_, hxphi⟩
      intro hxeq
      apply h8N
      rw [← hxeq]
      exact hx8
  · have hphi_bscale : (p ^ (e + 1) * b).totient =
        2 ^ t * p ^ e * b.totient := hphi_scale b hpnb
    have hxphi : (p ^ (e + 1) * b).totient =
        (4 * (p ^ (e + 1) * y)).totient := by
      calc
        (p ^ (e + 1) * b).totient = 2 ^ t * p ^ e * b.totient := hphi_bscale
        _ = 2 ^ t * p ^ e * (4 * y).totient := by rw [hbphi]
        _ = (4 * (p ^ (e + 1) * y)).totient := hphiN.symm
    refine ⟨p ^ (e + 1) * b,
      Nat.mul_pos (pow_pos hp.pos _) hbpos, ?_, hxphi⟩
    intro hxeq
    apply hbne
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos (e + 1))
    calc
      p ^ (e + 1) * b = 4 * (p ^ (e + 1) * y) := hxeq
      _ = p ^ (e + 1) * (4 * y) := by ring

end Carmichael

#print axioms Carmichael.Counterexample.descend_fermat
