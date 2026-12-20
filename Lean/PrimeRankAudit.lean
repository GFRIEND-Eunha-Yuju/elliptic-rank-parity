import PrimeRanks
open ECParity ECParity.Prime
example : ∃ n : ℕ, Module.rank ℤ (E11 ℚ).toAffine.Point = (n : Cardinal) ∧
    Module.finrank ℤ (E11 ℚ).toAffine.Point = n ∧ Even n := @rank11
example : ∃ n : ℕ, Module.rank ℤ (E37 ℚ).toAffine.Point = (n : Cardinal) ∧
    Module.finrank ℤ (E37 ℚ).toAffine.Point = n ∧ Odd n := @rank37
example : Even (Module.finrank ℤ (E11 ℚ).toAffine.Point) := @even11
example : Odd (Module.finrank ℤ (E37 ℚ).toAffine.Point) := @odd37
#check @rank11
#check @rank37
#check @even11
#check @odd37
#print axioms ECParity.Prime.rank11
#print axioms ECParity.Prime.rank37
#print axioms ECParity.Prime.even11
#print axioms ECParity.Prime.odd37
