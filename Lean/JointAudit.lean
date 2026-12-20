import CompletionFinal
open OAI.NumberTheory.RankCircuits ECParity.Euler
example : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
    (∃! d, IsCompletedTuple E d) ∧ ∀ d, IsCompletedTuple E d → ∃! n : ℕ,
      Module.rank ℤ E.toAffine.Point = (n : Cardinal) ∧ analyticOrderAt d.1 1 = n ∧
      Module.finrank ℤ E.toAffine.Point = n ∧ d.2.2.2 = rootNumber E ∧
      d.2.2.2 = (-1 : ℂ) ^ n ∧ d.2.2.2 = (-1 : ℂ) ^ Module.finrank ℤ E.toAffine.Point :=
  @unique_completed_parity
#check @ECParity.Euler.unique_completed_parity
#print axioms ECParity.Euler.unique_completed_parity
