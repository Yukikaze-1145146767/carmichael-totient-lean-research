import CTC.NearbyTotientMate

namespace Carmichael

theorem Counterexample.three_prime_cover {x : ℕ} (hx : Counterexample x) :
    3557 ^ 2 ∣ x ∨ 3823 ^ 2 ∣ x ∨ 37339 ^ 2 ∣ x := by
  by_contra hcover
  have h3557 : ¬ 3557 ^ 2 ∣ x := by
    intro h
    exact hcover (Or.inl h)
  have h3823 : ¬ 3823 ^ 2 ∣ x := by
    intro h
    exact hcover (Or.inr (Or.inl h))
  have h37339 : ¬ 37339 ^ 2 ∣ x := by
    intro h
    exact hcover (Or.inr (Or.inr h))
  obtain ⟨y, hy, hyx, _, hphi, _, _⟩ :=
    nearby_totient_mate hx.1 hx.four_dvd h3557 h3823 h37339
  exact hx.2 ⟨y, hy, hyx, hphi⟩

end Carmichael

#print axioms Carmichael.Counterexample.three_prime_cover
