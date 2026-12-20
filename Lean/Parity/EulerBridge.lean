import Parity.Sign
import Parity.Reflection
import Parity.Completion
import OAI.NumberTheory.BSD.Statement
import OAI.NumberTheory.RankCircuits.Arithmetic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-! A bridge between the two unmodified upstream interfaces. This file imports
only the statements, and takes their proofs as explicit arguments. -/

open OAI.NumberTheory OAI.NumberTheory.RankCircuits Filter
open scoped Topology

namespace ECParity.Euler

/-- Both interfaces use exactly the same local polynomials, even at the bad primes.
Apply the rank theorem to the very function in the completion, not to a fresh witness. -/
theorem sign_eq (bsd : BSD.MainStatement) (E : WeierstrassCurve ℚ)
    [E.IsElliptic] {w : ℂ} (hw : IsSign E w) :
    (-1 : ℂ) ^ Module.finrank ℤ E.toAffine.Point = w := by
  obtain ⟨L, Λ, N, hL, _, hN, hcomp, hfe⟩ := hw
  have he : EllipticRank.IsLFunction E L := hL
  obtain ⟨a, ha, hr⟩ := (bsd E inferInstance).2 L he
  change Module.rank ℤ E.toAffine.Point = (a : Cardinal) at hr
  have hf := Module.finrank_eq_of_rank_eq hr
  rw [hf]
  have hm := (hL.1.analyticAt 1).meromorphicAt
  have ho : meromorphicOrderAt L 1 = (a : ℤ) := by
    rw [(hL.1.analyticAt 1).meromorphicOrderAt_eq, ha, ENat.map_natCast]
  apply sign_of_reflection (completed_meromorphicAt hN hm) ((completed_order hN hm).trans ho)
  have hlo : ∀ᶠ s : ℂ in 𝓝 1, 0 < s.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
  have hhi : ∀ᶠ s : ℂ in 𝓝 1, s.re < 2 :=
    (isOpen_lt Complex.continuous_re continuous_const).mem_nhds (by simp)
  filter_upwards [hlo.filter_mono nhdsWithin_le_nhds, hhi.filter_mono nhdsWithin_le_nhds]
    with s hs ht
  have hs' : 0 < (2 - s).re := by simpa using sub_pos.mpr ht
  have h := hfe (2 - s)
  rw [sub_sub_cancel, hcomp s hs, hcomp (2 - s) hs'] at h
  exact h

/-- The sign can vary neither with the witnesses nor with the candidate level. -/
theorem sign_unique (bsd : BSD.MainStatement) (modular : CompletionExistence)
    (E : WeierstrassCurve ℚ) [E.IsElliptic] : ∃! w, IsSign E w := by
  obtain ⟨w, hw⟩ := sign_exists modular E
  exact ⟨w, hw, fun v hv ↦ (sign_eq bsd E hv).symm.trans (sign_eq bsd E hw)⟩

/-- A sign chosen using the existence of a completion alone. -/
noncomputable def rootFrom (modular : CompletionExistence) (E : WeierstrassCurve ℚ)
    [E.IsElliptic] : ℂ := Classical.choose (sign_exists modular E)

theorem rootFrom_spec (modular : CompletionExistence) (E : WeierstrassCurve ℚ)
    [E.IsElliptic] : IsSign E (rootFrom modular E) :=
  Classical.choose_spec (sign_exists modular E)

theorem parity_of_inputs (bsd : BSD.MainStatement) (modular : CompletionExistence)
    (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    (-1 : ℂ) ^ Module.finrank ℤ E.toAffine.Point = rootFrom modular E :=
  sign_eq bsd E (rootFrom_spec modular E)

end ECParity.Euler
