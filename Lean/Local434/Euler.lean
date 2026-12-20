import Local434.Split
import Local434.Transport
import OAI.NumberTheory.RankCircuits.Arithmetic
import OAI.NumberTheory.EllipticRank.Statement

/-! # Euler-factor tests on the actual internally selected equations

Both upstream interfaces evaluate the same mathlib polynomial. We keep the
minimal-model choice inside `localPolynomial` and prove the resulting factors.
-/
namespace ECParity
open WeierstrassCurve Polynomial OAI.NumberTheory OAI.NumberTheory.RankCircuits

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance : Fact (Nat.Prime 37) := ⟨by decide⟩

section AllPrimes
variable (p : ℕ) [Fact p.Prime]

theorem E11_chosen_reduction :
    (HasGoodReduction ℤ_[p] (((E11 ℚ).baseChange ℚ_[p]).minimal ℤ_[p]) ↔ p ≠ 11) ∧
    (HasMultiplicativeReduction ℤ_[p] (((E11 ℚ).baseChange ℚ_[p]).minimal ℤ_[p]) ↔ p = 11) := by
  have he : ((E11 ℚ).baseChange ℚ_[p]).IsElliptic := by
    have := E11_elliptic
    unfold WeierstrassCurve.baseChange
    infer_instance
  obtain ⟨hm, hg, ht⟩ := E11_reduction p
  obtain ⟨h₁, h₂, _⟩ := minimal_tests ℤ_[p] ((E11 ℚ).baseChange ℚ_[p])
  exact ⟨h₁.trans hg, h₂.trans ht⟩

theorem E37_chosen_reduction :
    (HasGoodReduction ℤ_[p] (((E37 ℚ).baseChange ℚ_[p]).minimal ℤ_[p]) ↔ p ≠ 37) ∧
    (HasMultiplicativeReduction ℤ_[p] (((E37 ℚ).baseChange ℚ_[p]).minimal ℤ_[p]) ↔ p = 37) := by
  have he : ((E37 ℚ).baseChange ℚ_[p]).IsElliptic := by
    have := E37_elliptic
    unfold WeierstrassCurve.baseChange
    infer_instance
  obtain ⟨hm, hg, ht⟩ := E37_reduction p
  obtain ⟨h₁, h₂, _⟩ := minimal_tests ℤ_[p] ((E37 ℚ).baseChange ℚ_[p])
  exact ⟨h₁.trans hg, h₂.trans ht⟩
end AllPrimes

theorem E11_chosen_split :
    HasSplitMultiplicativeReduction ℤ_[11] (((E11 ℚ).baseChange ℚ_[11]).minimal ℤ_[11]) := by
  have he : ((E11 ℚ).baseChange ℚ_[11]).IsElliptic := by
    have := E11_elliptic
    unfold WeierstrassCurve.baseChange
    infer_instance
  have hm := (E11_reduction 11).1
  exact (minimal_tests ℤ_[11] ((E11 ℚ).baseChange ℚ_[11])).2.2.mpr E11_baseChange_split

theorem E37_chosen_nonsplit :
    HasMultiplicativeReduction ℤ_[37] (((E37 ℚ).baseChange ℚ_[37]).minimal ℤ_[37]) ∧
    ¬ HasSplitMultiplicativeReduction ℤ_[37] (((E37 ℚ).baseChange ℚ_[37]).minimal ℤ_[37]) := by
  have he : ((E37 ℚ).baseChange ℚ_[37]).IsElliptic := by
    have := E37_elliptic
    unfold WeierstrassCurve.baseChange
    infer_instance
  have hm := (E37_reduction 37).1
  have h := minimal_tests ℤ_[37] ((E37 ℚ).baseChange ℚ_[37])
  exact ⟨h.2.1.mpr E37_baseChange_nonsplit.1, mt h.2.2.mp E37_baseChange_nonsplit.2⟩

theorem E11_localPolynomial : ((E11 ℚ).baseChange ℚ_[11]).localPolynomial ℤ_[11] = 1 - X := by
  have hg := E11_chosen_split.toHasMultiplicativeReduction.not_hasGoodReduction
  simp only [localPolynomial, ite_eq_right hg, ite_eq_left E11_chosen_split]

theorem E37_localPolynomial : ((E37 ℚ).baseChange ℚ_[37]).localPolynomial ℤ_[37] = 1 + X := by
  obtain ⟨hm, hs⟩ := E37_chosen_nonsplit
  simp only [localPolynomial, ite_eq_right hm.not_hasGoodReduction, ite_eq_right hs, ite_eq_left hm]

/-- Actual local factors used by the modularity side of the upstream theorem. -/
theorem E11_HW_localFactor (s : ℂ) :
    HW.localFactor (E11 ℚ) s ⟨11, by decide⟩ = (1 - (11 : ℂ) ^ (-s))⁻¹ := by
  change ((((E11 ℚ).baseChange ℚ_[11]).localPolynomial ℤ_[11]).eval₂
    (Int.castRingHom ℂ) (((11 : ℕ) : ℂ) ^ (-s)))⁻¹ = _
  rw [E11_localPolynomial]
  simp

theorem E37_HW_localFactor (s : ℂ) :
    HW.localFactor (E37 ℚ) s ⟨37, by decide⟩ = (1 + (37 : ℂ) ^ (-s))⁻¹ := by
  change ((((E37 ℚ).baseChange ℚ_[37]).localPolynomial ℤ_[37]).eval₂
    (Int.castRingHom ℂ) (((37 : ℕ) : ℂ) ^ (-s)))⁻¹ = _
  rw [E37_localPolynomial]
  simp

/-- Actual local factors used by the rank side, by definitional equality. -/
theorem E11_rank_localFactor (s : ℂ) :
    EllipticRank.localFactor (E11 ℚ) s ⟨11, by decide⟩ = (1 - (11 : ℂ) ^ (-s))⁻¹ :=
  E11_HW_localFactor s

theorem E37_rank_localFactor (s : ℂ) :
    EllipticRank.localFactor (E37 ℚ) s ⟨37, by decide⟩ = (1 + (37 : ℂ) ^ (-s))⁻¹ :=
  E37_HW_localFactor s
end ECParity
