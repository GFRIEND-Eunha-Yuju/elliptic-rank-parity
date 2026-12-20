import Continuation434
import CompletionFinal

/-! The finite order of every meromorphic representative of the same product.
No value assigned at an isolated point enters this assertion. -/
open OAI.NumberTheory.RankCircuits
open Filter
open scoped Topology

namespace ECParity.Euler

/-- The separate meromorphic lemma and the modularity theorem use exactly
    the same local polynomial, at every rational prime. -/
theorem euler_product_iff (E : WeierstrassCurve ℚ) (G : ℂ → ℂ) :
    HW.Euler E G ↔ HasRationalEulerProduct E G := Iff.rfl

/-- One natural witness for the rank and all central orders. There exists a
    completion, so the quantification over representatives is not vacuous. -/
theorem parity_with_continuations (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    (∃! d, IsCompletedTuple E d) ∧ ∃! n : ℕ,
      Module.rank ℤ E.toAffine.Point = (n : Cardinal) ∧
      Module.finrank ℤ E.toAffine.Point = n ∧ (-1 : ℂ) ^ n = rootNumber E ∧
      (∀ d, IsCompletedTuple E d → analyticOrderAt d.1 1 = n ∧ d.2.2.2 = (-1 : ℂ) ^ n) ∧
      (∀ G : ℂ → ℂ, Meromorphic G → HasRationalEulerProduct E G →
        meromorphicOrderAt G 1 = (n : ℤ) ∧
          ∀ d, IsCompletedTuple E d → G =ᶠ[𝓝[≠] (1 : ℂ)] d.1) := by
  obtain ⟨unique, all⟩ := unique_completed_parity E
  obtain ⟨d, hd⟩ := unique.exists
  obtain ⟨n, ⟨hr, ho, hf, hw, hs, _⟩, _⟩ := all d hd
  refine ⟨unique, n, ⟨hr, hf, hs.symm.trans hw, ?_, ?_⟩, ?_⟩
  · intro d' hd'
    rw [unique.unique hd' hd]
    exact ⟨ho, hs⟩
  · intro G hG pG
    have pL := (euler_product_iff E d.1).mp hd.1.2
    obtain ⟨hgerm, _, horder⟩ := same_euler_product_analytic hG hd.1.1 pG pL
    refine ⟨horder n ho, ?_⟩
    intro d' hd'
    rw [unique.unique hd' hd]
    exact hgerm
  · rintro m ⟨_, hm, _⟩
    exact hm.symm.trans hf

end ECParity.Euler

#check @ECParity.Euler.euler_product_iff
#check @ECParity.Euler.parity_with_continuations
#print axioms ECParity.Euler.euler_product_iff
#print axioms ECParity.Euler.parity_with_continuations
