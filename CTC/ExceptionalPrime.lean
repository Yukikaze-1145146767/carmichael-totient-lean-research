import CTC.SupportRigidity
import CTC.OddFiber

/-!
An explicit finite set of hypotheses which produces a counterexample to the
totient uniqueness statement.  This is a conditional theorem only; it does
not assert that such an exceptional prime exists.
-/

namespace Carmichael

theorem counterexample_of_exceptional_prime
    {c h r t : ℕ}
    (hcpos : 0 < c) (hcodd : Odd c)
    (hcsq : ∀ p : ℕ, p.Prime → p ∣ c → p ^ 2 ∣ c)
    (hhpos : 0 < h) (_hhodd : Odd h)
    (hhsupp : ∀ p : ℕ, p.Prime → p ∣ h → p ∣ c)
    (hr : r.Prime) (ht : 2 ≤ t)
    (hrrel : r - 1 = 2 ^ t * h)
    (hrtot : ¬ r ∣ (4 * h * c).totient)
    (hprime : ∀ q : ℕ, q.Prime → q - 1 ∣ (4 * h * c).totient →
      q ∣ 4 * c ∨ q = r) :
    Counterexample (4 * h * c) := by
  have hNpos : 0 < 4 * h * c :=
    Nat.mul_pos (Nat.mul_pos (by norm_num) hhpos) hcpos
  have hNform : 4 * h * c = h * (4 * c) := by ring

  have h4csq : ∀ p : ℕ, p.Prime → p ∣ 4 * c → p ^ 2 ∣ 4 * c := by
    intro p hp hp4c
    rcases hp.dvd_mul.mp hp4c with hp4 | hpc
    · have hp2 : p ∣ 2 := by
        apply hp.dvd_of_dvd_pow (n := 2)
        simpa using hp4
      have hpeq : p = 2 :=
        ((Nat.dvd_prime Nat.prime_two).mp hp2).resolve_left hp.ne_one
      subst p
      exact dvd_mul_of_dvd_left (by norm_num : 4 ∣ 4) c
    · exact dvd_mul_of_dvd_right (hcsq p hp hpc) 4

  have hNsq : ∀ p : ℕ, p.Prime → p ∣ 4 * h * c →
      p ^ 2 ∣ 4 * h * c := by
    intro p hp hpN
    have hp4c : p ∣ 4 * c := by
      have hpN' : p ∣ 4 * (h * c) := by
        simpa [Nat.mul_assoc] using hpN
      rcases hp.dvd_mul.mp hpN' with hp4 | hphc
      · exact dvd_mul_of_dvd_left hp4 c
      · rcases hp.dvd_mul.mp hphc with hph | hpc
        · exact dvd_mul_of_dvd_right (hhsupp p hp hph) 4
        · exact dvd_mul_of_dvd_right hpc 4
    rw [hNform]
    exact dvd_mul_of_dvd_right (h4csq p hp hp4c) h

  have hphiN : (4 * h * c).totient = 2 * h * c.totient := by
    calc
      (4 * h * c).totient = (h * (4 * c)).totient := by rw [hNform]
      _ = h * (4 * c).totient := by
        apply totient_mul_of_prime_support
        intro p hp hph
        exact dvd_mul_of_dvd_right (hhsupp p hp hph) 4
      _ = h * (2 * c.totient) := by rw [totient_four_mul_odd hcodd]
      _ = 2 * h * c.totient := by ring

  have prime_pred_dvd_totient :
      ∀ {m q : ℕ}, q.Prime → q ∣ m → q - 1 ∣ m.totient := by
    intro m q hq hqm
    rw [← Nat.totient_prime hq]
    exact Nat.totient_dvd_of_dvd hqm

  have hnot8 : ¬ 8 ∣ 4 * c := by
    intro h8
    obtain ⟨u, hu⟩ := h8
    apply hcodd.not_two_dvd_nat
    refine ⟨u, ?_⟩
    omega

  refine ⟨hNpos, ?_⟩
  rintro ⟨k, hkpos, hkne, hkphi⟩

  have hr2not : ¬ r ^ 2 ∣ k := by
    intro hr2
    obtain ⟨u, hu⟩ := hr2
    have hkform : k = r * (r * u) := by
      rw [hu, pow_two]
      ring
    have hrphik : r ∣ k.totient := by
      rw [hkform, Nat.totient_mul_of_prime_of_dvd hr (dvd_mul_right r u)]
      exact dvd_mul_right r (r * u).totient
    apply hrtot
    rw [← hkphi]
    exact hrphik

  by_cases hrk : r ∣ k
  · obtain ⟨s, hks⟩ := hrk
    have hspos : 0 < s := by
      by_contra hs0
      have hszero : s = 0 := by omega
      rw [hszero, Nat.mul_zero] at hks
      omega
    have hrs : ¬ r ∣ s := by
      intro hrs
      apply hr2not
      obtain ⟨u, hu⟩ := hrs
      refine ⟨u, ?_⟩
      rw [hks, hu, pow_two]
      ring
    have hssupp : ∀ p : ℕ, p.Prime → p ∣ s → p ∣ 4 * c := by
      intro p hp hps
      have hpk : p ∣ k := by
        rw [hks]
        exact dvd_mul_of_dvd_right hps r
      have hpred : p - 1 ∣ (4 * h * c).totient := by
        rw [← hkphi]
        exact prime_pred_dvd_totient hp hpk
      rcases hprime p hp hpred with hp4 | hpr
      · exact hp4
      · exact (hrs (by simpa [hpr] using hps)).elim
    have hphiks : (2 ^ t * h) * s.totient = 2 * h * c.totient := by
      calc
        (2 ^ t * h) * s.totient = (r - 1) * s.totient := by rw [hrrel]
        _ = (r * s).totient :=
          (Nat.totient_mul_of_prime_of_not_dvd hr hrs).symm
        _ = k.totient := by rw [hks]
        _ = (4 * h * c).totient := hkphi
        _ = 2 * h * c.totient := hphiN
    have hcancel : 2 ^ t * s.totient = 2 * c.totient := by
      apply Nat.eq_of_mul_eq_mul_left hhpos
      calc
        h * (2 ^ t * s.totient) = (2 ^ t * h) * s.totient := by ring
        _ = 2 * h * c.totient := hphiks
        _ = h * (2 * c.totient) := by ring

    by_cases hsodd : Odd s
    · let x := 2 ^ (t + 1) * s
      have hxpos : 0 < x := by
        dsimp [x]
        exact Nat.mul_pos (pow_pos (by omega) _) hspos
      have hxphi : x.totient = (4 * c).totient := by
        dsimp [x]
        calc
          (2 ^ (t + 1) * s).totient =
              2 ^ ((t + 1) - 1) * s.totient :=
            totient_two_pow_mul_odd_pos (by omega) hsodd
          _ = 2 ^ t * s.totient := by congr 2
          _ = 2 * c.totient := hcancel
          _ = (4 * c).totient := (totient_four_mul_odd hcodd).symm
      have hxupport : ∀ p : ℕ, p.Prime → p ∣ x → p ∣ 4 * c := by
        intro p hp hpx
        dsimp [x] at hpx
        rcases hp.dvd_mul.mp hpx with hppow | hps
        · have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow hppow
          have hpeq : p = 2 :=
            ((Nat.dvd_prime Nat.prime_two).mp hp2).resolve_left hp.ne_one
          subst p
          exact dvd_mul_of_dvd_left (by norm_num : 2 ∣ 4) c
        · exact hssupp p hp hps
      have hxeq : x = 4 * c :=
        eq_of_totient_eq_of_squarefull_support
          (by omega) hxpos h4csq hxupport hxphi
      have h8x : 8 ∣ x := by
        dsimp [x]
        have htexp : t + 1 = 3 + (t - 2) := by omega
        refine ⟨2 ^ (t - 2) * s, ?_⟩
        calc
          2 ^ (t + 1) * s = (2 ^ 3 * 2 ^ (t - 2)) * s := by
            rw [htexp, pow_add]
          _ = 8 * (2 ^ (t - 2) * s) := by norm_num; ring
      rw [hxeq] at h8x
      exact hnot8 h8x
    · have hseven : Even s := Nat.not_odd_iff_even.mp hsodd
      let x := 2 ^ t * s
      have hxpos : 0 < x := by
        dsimp [x]
        exact Nat.mul_pos (pow_pos (by omega) _) hspos
      have h2support : ∀ p : ℕ, p.Prime → p ∣ 2 ^ t → p ∣ s := by
        intro p hp hppow
        have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow hppow
        have hpeq : p = 2 :=
          ((Nat.dvd_prime Nat.prime_two).mp hp2).resolve_left hp.ne_one
        rw [hpeq]
        exact even_iff_two_dvd.mp hseven
      have hxphi : x.totient = (4 * c).totient := by
        dsimp [x]
        calc
          (2 ^ t * s).totient = 2 ^ t * s.totient :=
            totient_mul_of_prime_support h2support
          _ = 2 * c.totient := hcancel
          _ = (4 * c).totient := (totient_four_mul_odd hcodd).symm
      have hxupport : ∀ p : ℕ, p.Prime → p ∣ x → p ∣ 4 * c := by
        intro p hp hpx
        dsimp [x] at hpx
        rcases hp.dvd_mul.mp hpx with hppow | hps
        · have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow hppow
          have hpeq : p = 2 :=
            ((Nat.dvd_prime Nat.prime_two).mp hp2).resolve_left hp.ne_one
          subst p
          exact dvd_mul_of_dvd_left (by norm_num : 2 ∣ 4) c
        · exact hssupp p hp hps
      have hxeq : x = 4 * c :=
        eq_of_totient_eq_of_squarefull_support
          (by omega) hxpos h4csq hxupport hxphi
      have h8x : 8 ∣ x := by
        dsimp [x]
        have htexp : t = 2 + (t - 2) := by omega
        obtain ⟨u, hu⟩ := even_iff_two_dvd.mp hseven
        refine ⟨2 ^ (t - 2) * u, ?_⟩
        have hpows : 2 ^ t = 2 ^ 2 * 2 ^ (t - 2) := by
          calc
            2 ^ t = 2 ^ (2 + (t - 2)) :=
              congrArg (fun z => 2 ^ z) htexp
            _ = 2 ^ 2 * 2 ^ (t - 2) := by rw [pow_add]
        calc
          2 ^ t * s = (2 ^ 2 * 2 ^ (t - 2)) * (2 * u) := by
            rw [hpows, hu]
          _ = 8 * (2 ^ (t - 2) * u) := by norm_num; ring
      rw [hxeq] at h8x
      exact hnot8 h8x
  · have hksupp : ∀ p : ℕ, p.Prime → p ∣ k → p ∣ 4 * h * c := by
      intro p hp hpk
      have hpred : p - 1 ∣ (4 * h * c).totient := by
        rw [← hkphi]
        exact prime_pred_dvd_totient hp hpk
      rcases hprime p hp hpred with hp4 | hpr
      · rw [hNform]
        exact dvd_mul_of_dvd_right hp4 h
      · exact (hrk (by simpa [hpr] using hpk)).elim
    have hkeq := eq_of_totient_eq_of_squarefull_support
      hNpos hkpos hNsq hksupp hkphi
    exact hkne hkeq

end Carmichael

#print axioms Carmichael.counterexample_of_exceptional_prime
