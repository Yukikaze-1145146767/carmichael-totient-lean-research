import CTC.UniversalTotientMultiplier
import CTC.TrialDivision

namespace Carmichael.TopBlocks37

theorem prime_3 : Nat.Prime 3 :=
  by decide

theorem prime_2 : Nat.Prime 2 :=
  by decide

theorem mult_1 : SupportedTotientMultiplier 1 :=
  supportedMultiplier_one

theorem mult_2 : SupportedTotientMultiplier 2 :=
  supportedMultiplier_prime_step prime_2 1 (by decide) mult_1 mult_1

theorem mult_4 : SupportedTotientMultiplier 4 :=
  supportedMultiplier_prime_step prime_2 2 (by decide) mult_1 mult_1

theorem mult_324 : SupportedTotientMultiplier 324 :=
  supportedMultiplier_prime_step prime_3 4 (by decide) mult_2 mult_4

theorem prime_37 : Nat.Prime 37 :=
  prime_of_trialInterval (k := 1) (by decide) (by decide) (by decide) (by decide)

theorem prime_149 : Nat.Prime 149 :=
  prime_of_trialInterval (k := 3) (by decide) (by decide) (by decide) (by decide)

theorem mult_8 : SupportedTotientMultiplier 8 :=
  supportedMultiplier_prime_step prime_2 3 (by decide) mult_1 mult_1

theorem mult_216 : SupportedTotientMultiplier 216 :=
  supportedMultiplier_prime_step prime_3 3 (by decide) mult_4 mult_8

theorem prime_223 : Nat.Prime 223 :=
  prime_of_trialInterval (k := 3) (by decide) (by decide) (by decide) (by decide)

theorem mult_24 : SupportedTotientMultiplier 24 :=
  supportedMultiplier_prime_step prime_3 1 (by decide) mult_4 mult_8

theorem prime_1999 : Nat.Prime 1999 :=
  prime_of_trialInterval (k := 5) (by decide) (by decide) (by decide) (by decide)

theorem mult_54 : SupportedTotientMultiplier 54 :=
  supportedMultiplier_prime_step prime_3 3 (by decide) mult_1 mult_2

theorem mult_6 : SupportedTotientMultiplier 6 :=
  supportedMultiplier_prime_step prime_3 1 (by decide) mult_1 mult_2

theorem prime_5477 : Nat.Prime 5477 :=
  prime_of_trialInterval (k := 6) (by decide) (by decide) (by decide) (by decide)

end Carmichael.TopBlocks37
