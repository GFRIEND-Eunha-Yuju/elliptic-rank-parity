import PaperParity
import ExactAudit
import PrimeGeometry
import PrimeRanks

/-! # Rank parity over the rationals

A single entry point for the note and both examples. The sign in the theorem
is fixed by the all-prime Euler product and the functional equation, not by rank.
The finite witness rules out the default value of `finrank` at infinite rank.
-/
namespace ECParity
open Euler Inspection

/-- The rank is finite, and its parity determines exactly which scalar occurs
in the functional equation. No conductor or sign is supplied as a hypothesis. -/
theorem rank_parity (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃! n : ℕ, Module.rank ℤ E.toAffine.Point = (n : Cardinal) ∧
      Module.finrank ℤ E.toAffine.Point = n ∧ (-1 : ℂ) ^ n = rootNumber E ∧
      ∀ w : ℂ, (∃ (L Λ : ℂ → ℂ) (N : ℕ), EulerContinuation E L ∧
        Differentiable ℂ Λ ∧ 0 < N ∧
        (∀ s : ℂ, 0 < s.re → Λ s =
          (N : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * L s) ∧
        ∀ s : ℂ, Λ (2 - s) = w * Λ s) ↔ (-1 : ℂ) ^ n = w := by
  obtain ⟨_, n, ⟨hr, hf, hw, _⟩, _⟩ := parity_with_continuations E
  refine ⟨n, ⟨hr, hf, hw, ?_⟩, ?_⟩
  · intro w
    rw [← hf]
    exact literal_parity E w
  · rintro m ⟨_, hm, _⟩
    exact hm.symm.trans hf

end ECParity

#check @ECParity.rank_parity
#print axioms ECParity.rank_parity
