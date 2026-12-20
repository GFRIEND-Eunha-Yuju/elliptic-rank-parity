import CompletionPack
open OAI.NumberTheory.RankCircuits ECParity.Euler
example : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
    (∃ (L : ℂ → ℂ) (n : ℕ), HW.IsLFunction E L ∧ analyticOrderAt L 1 = n ∧
      Module.rank ℤ E.toAffine.Point = (n : Cardinal)) → CompletedRankParity E :=
  @unique_completed_parity_of_rank
#check @ECParity.Euler.unique_completed_parity_of_rank
#print axioms ECParity.Euler.unique_completed_parity_of_rank
