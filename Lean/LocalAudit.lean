import Local434.Euler

/-! # Exact-type checks against the rational equations and both OAI interfaces

There are no local reduction instances or curve hypotheses in the concrete checks.
The only facts introduced here are proofs that 11 and 37 are prime.
-/
open WeierstrassCurve ECParity Polynomial OAI.NumberTheory OAI.NumberTheory.RankCircuits

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance : Fact (Nat.Prime 37) := ⟨by decide⟩

example : E11 ℚ = (⟨0, -1, 1, 0, 0⟩ : WeierstrassCurve ℚ) := rfl
example : E37 ℚ = (⟨0, 0, 1, -1, 0⟩ : WeierstrassCurve ℚ) := rfl
example : (E11 ℚ).IsElliptic := @E11_elliptic
example : (E37 ℚ).IsElliptic := @E37_elliptic

example : ∀ (p : ℕ) [Fact p.Prime], (E11 ℚ).baseChange ℚ_[p] = E11 ℚ_[p] := @E11_baseChange
example : ∀ (p : ℕ) [Fact p.Prime], (E37 ℚ).baseChange ℚ_[p] = E37 ℚ_[p] := @E37_baseChange

example : ∀ (p : ℕ) [Fact p.Prime],
    IsMinimal ℤ_[p] ((E11 ℚ).baseChange ℚ_[p]) ∧
    (HasGoodReduction ℤ_[p] ((E11 ℚ).baseChange ℚ_[p]) ↔ p ≠ 11) ∧
    (HasMultiplicativeReduction ℤ_[p] ((E11 ℚ).baseChange ℚ_[p]) ↔ p = 11) := @E11_reduction

example : ∀ (p : ℕ) [Fact p.Prime],
    IsMinimal ℤ_[p] ((E37 ℚ).baseChange ℚ_[p]) ∧
    (HasGoodReduction ℤ_[p] ((E37 ℚ).baseChange ℚ_[p]) ↔ p ≠ 37) ∧
    (HasMultiplicativeReduction ℤ_[p] ((E37 ℚ).baseChange ℚ_[p]) ↔ p = 37) := @E37_reduction

example : HasSplitMultiplicativeReduction ℤ_[11] ((E11 ℚ).baseChange ℚ_[11]) := @E11_baseChange_split
example : HasMultiplicativeReduction ℤ_[37] ((E37 ℚ).baseChange ℚ_[37]) ∧
    ¬ HasSplitMultiplicativeReduction ℤ_[37] ((E37 ℚ).baseChange ℚ_[37]) := @E37_baseChange_nonsplit

example (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [IsMinimal R W] [W.IsElliptic] :
    (HasGoodReduction R (W.minimal R) ↔ HasGoodReduction R W) ∧
    (HasMultiplicativeReduction R (W.minimal R) ↔ HasMultiplicativeReduction R W) ∧
    (HasSplitMultiplicativeReduction R (W.minimal R) ↔ HasSplitMultiplicativeReduction R W) :=
  minimal_tests R W

example : ∀ (p : ℕ) [Fact p.Prime],
    (HasGoodReduction ℤ_[p] (((E11 ℚ).baseChange ℚ_[p]).minimal ℤ_[p]) ↔ p ≠ 11) ∧
    (HasMultiplicativeReduction ℤ_[p] (((E11 ℚ).baseChange ℚ_[p]).minimal ℤ_[p]) ↔ p = 11) :=
  @E11_chosen_reduction

example : ∀ (p : ℕ) [Fact p.Prime],
    (HasGoodReduction ℤ_[p] (((E37 ℚ).baseChange ℚ_[p]).minimal ℤ_[p]) ↔ p ≠ 37) ∧
    (HasMultiplicativeReduction ℤ_[p] (((E37 ℚ).baseChange ℚ_[p]).minimal ℤ_[p]) ↔ p = 37) :=
  @E37_chosen_reduction

example : HasSplitMultiplicativeReduction ℤ_[11] (((E11 ℚ).baseChange ℚ_[11]).minimal ℤ_[11]) :=
  @E11_chosen_split
example : HasMultiplicativeReduction ℤ_[37] (((E37 ℚ).baseChange ℚ_[37]).minimal ℤ_[37]) ∧
    ¬ HasSplitMultiplicativeReduction ℤ_[37] (((E37 ℚ).baseChange ℚ_[37]).minimal ℤ_[37]) :=
  @E37_chosen_nonsplit

example : ((E11 ℚ).baseChange ℚ_[11]).localPolynomial ℤ_[11] = 1 - X := @E11_localPolynomial
example : ((E37 ℚ).baseChange ℚ_[37]).localPolynomial ℤ_[37] = 1 + X := @E37_localPolynomial

example : ∀ s : ℂ, HW.localFactor (E11 ℚ) s ⟨11, by decide⟩ = (1 - (11 : ℂ) ^ (-s))⁻¹ :=
  @E11_HW_localFactor
example : ∀ s : ℂ, HW.localFactor (E37 ℚ) s ⟨37, by decide⟩ = (1 + (37 : ℂ) ^ (-s))⁻¹ :=
  @E37_HW_localFactor
example : ∀ s : ℂ, EllipticRank.localFactor (E11 ℚ) s ⟨11, by decide⟩ = (1 - (11 : ℂ) ^ (-s))⁻¹ :=
  @E11_rank_localFactor
example : ∀ s : ℂ, EllipticRank.localFactor (E37 ℚ) s ⟨37, by decide⟩ = (1 + (37 : ℂ) ^ (-s))⁻¹ :=
  @E37_rank_localFactor

#print ECParity.E11
#print ECParity.E37
#print WeierstrassCurve.localPolynomial
#print OAI.NumberTheory.RankCircuits.HW.localFactor
#print OAI.NumberTheory.EllipticRank.localFactor
#check @ECParity.E11_elliptic
#check @ECParity.E37_elliptic
#check @ECParity.E11_baseChange
#check @ECParity.E37_baseChange
#check @ECParity.E11_reduction
#check @ECParity.E37_reduction
#check @ECParity.E11_baseChange_split
#check @ECParity.E37_baseChange_nonsplit
#check @ECParity.minimal_tests
#check @ECParity.E11_chosen_reduction
#check @ECParity.E37_chosen_reduction
#check @ECParity.E11_chosen_split
#check @ECParity.E37_chosen_nonsplit
#check @ECParity.E11_localPolynomial
#check @ECParity.E37_localPolynomial
#check @ECParity.E11_HW_localFactor
#check @ECParity.E37_HW_localFactor
#check @ECParity.E11_rank_localFactor
#check @ECParity.E37_rank_localFactor
#print axioms ECParity.E11_elliptic
#print axioms ECParity.E37_elliptic
#print axioms ECParity.E11_baseChange
#print axioms ECParity.E37_baseChange
#print axioms ECParity.E11_reduction
#print axioms ECParity.E37_reduction
#print axioms ECParity.E11_baseChange_split
#print axioms ECParity.E37_baseChange_nonsplit
#print axioms ECParity.minimal_tests
#print axioms ECParity.E11_chosen_reduction
#print axioms ECParity.E37_chosen_reduction
#print axioms ECParity.E11_chosen_split
#print axioms ECParity.E37_chosen_nonsplit
#print axioms ECParity.E11_localPolynomial
#print axioms ECParity.E37_localPolynomial
#print axioms ECParity.E11_HW_localFactor
#print axioms ECParity.E37_HW_localFactor
#print axioms ECParity.E11_rank_localFactor
#print axioms ECParity.E37_rank_localFactor
