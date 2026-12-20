import Parity.Completion
import OAI.NumberTheory.RankCircuits.Arithmetic

open OAI.NumberTheory.RankCircuits
namespace ECParity.Euler

/-- The sign of an entire completion of the actual Euler product at all primes.
Neither the rank nor the order of vanishing occurs in this definition. -/
def IsSign (E : WeierstrassCurve ℚ) (w : ℂ) : Prop :=
  ∃ (L Λ : ℂ → ℂ) (N : ℕ),
    HW.IsLFunction E L ∧ Differentiable ℂ Λ ∧ 0 < N ∧
    (∀ s : ℂ, 0 < s.re → Λ s = completed N L s) ∧
    ∀ s : ℂ, Λ (2 - s) = w * Λ s

/-- No rank input is used to produce the sign. -/
theorem sign_exists (modular : CompletionExistence) (E : WeierstrassCurve ℚ)
    [E.IsElliptic] : ∃ w, IsSign E w := by
  obtain ⟨L, Λ, hL, hΛ, ⟨N, hN, hcomp⟩, w, _, hfe⟩ := modular E inferInstance
  exact ⟨w, L, Λ, N, hL, hΛ, hN, hcomp, hfe⟩

end ECParity.Euler
