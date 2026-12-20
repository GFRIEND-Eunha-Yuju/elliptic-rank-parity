import Parity.Sign
import OAI.NumberTheory.RankCircuits.LT.Coda
import OAI.NumberTheory.RankCircuits.XL.Modularity

/-! This module imports neither a rank theorem nor a statement of BSD. -/
open OAI.NumberTheory.RankCircuits
namespace ECParity.Euler

theorem completions : CompletionExistence := XL.Modularity.completion LT.modularity

theorem signed_completion (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ w : ℂ, (w = 1 ∨ w = -1) ∧ IsSign E w := by
  obtain ⟨L, Λ, hL, hΛ, ⟨N, hN, hcomp⟩, w, hw, hfe⟩ := completions E inferInstance
  exact ⟨w, hw, L, Λ, N, hL, hΛ, hN, hcomp, hfe⟩

noncomputable def rootNumber (E : WeierstrassCurve ℚ) [E.IsElliptic] : ℂ :=
  Classical.choose (signed_completion E)

theorem rootNumber_spec (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    IsSign E (rootNumber E) := (Classical.choose_spec (signed_completion E)).2

theorem rootNumber_cases (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    rootNumber E = 1 ∨ rootNumber E = -1 := (Classical.choose_spec (signed_completion E)).1

end ECParity.Euler
