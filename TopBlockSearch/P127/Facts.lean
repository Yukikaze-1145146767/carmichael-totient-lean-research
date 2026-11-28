import CTC.UniversalTotientMultiplier
import CTC.TrialDivision

namespace Carmichael.TopBlocks127

theorem prime_3 : Nat.Prime 3 :=
  by decide

theorem mult_1 : SupportedTotientMultiplier 1 :=
  supportedMultiplier_one

theorem prime_2 : Nat.Prime 2 :=
  by decide

theorem mult_2 : SupportedTotientMultiplier 2 :=
  supportedMultiplier_prime_step prime_2 1 (by decide) mult_1 mult_1

theorem mult_54 : SupportedTotientMultiplier 54 :=
  supportedMultiplier_prime_step prime_3 3 (by decide) mult_1 mult_2

theorem prime_127 : Nat.Prime 127 :=
  prime_of_trialInterval (k := 3) (by decide) (by decide) (by decide) (by decide)

theorem prime_37339 : Nat.Prime 37339 :=
  prime_of_trialInterval (k := 7) (by decide) (by decide) (by decide) (by decide)

theorem prime_7 : Nat.Prime 7 :=
  prime_of_trialInterval (k := 0) (by decide) (by decide) (by decide) (by decide)

theorem mult_6 : SupportedTotientMultiplier 6 :=
  supportedMultiplier_prime_step prime_3 1 (by decide) mult_1 mult_2

theorem mult_294 : SupportedTotientMultiplier 294 :=
  supportedMultiplier_prime_step prime_7 2 (by decide) mult_1 mult_6

theorem prime_870967 : Nat.Prime 870967 :=
  prime_of_trialInterval (k := 9) (by decide) (by decide) (by decide) (by decide)

theorem prime_602224603 : Nat.Prime 602224603 :=
  prime_of_trialInterval (k := 14) (by decide) (by decide) (by decide) (by decide)

theorem mult_18 : SupportedTotientMultiplier 18 :=
  supportedMultiplier_prime_step prime_3 2 (by decide) mult_1 mult_2

theorem prime_1806673807 : Nat.Prime 1806673807 :=
  prime_of_trialInterval (k := 15) (by decide) (by decide) (by decide) (by decide)

theorem prime_2287 : Nat.Prime 2287 :=
  prime_of_trialInterval (k := 5) (by decide) (by decide) (by decide) (by decide)

end Carmichael.TopBlocks127
