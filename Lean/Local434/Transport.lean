import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction

/-! # Comparing minimal equations in mathlib's reduction tests

The curve used inside `localPolynomial` is chosen, even when its input is already
minimal. We compare both equations, without asserting equality of their coefficients.
-/
namespace ECParity
open WeierstrassCurve IsDedekindDomain.HeightOneSpectrum IsDiscreteValuationRing

section Valuations
variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
variable {W V : WeierstrassCurve K} [IsMinimal R W] [IsMinimal R V]

private theorem delta_le {D : VariableChange K} (hd : D • W = V) :
    valuation K (maximalIdeal R) V.Δ ≤ valuation K (maximalIdeal R) W.Δ := by
  have hint : WeierstrassCurve.IsIntegral R (D • W) := by rw [hd]; infer_instance
  have h := (IsMinimal.val_Δ_maximal (R := R) (W := W)).le hint
  rw [one_smul, hd] at h
  change (valuation_Δ_aux R V).val ≤ (valuation_Δ_aux R W).val at h
  rwa [valuation_Δ_aux_eq_of_isIntegral, valuation_Δ_aux_eq_of_isIntegral] at h

private theorem delta_eq {D : VariableChange K} (hd : D • W = V) :
    valuation K (maximalIdeal R) V.Δ = valuation K (maximalIdeal R) W.Δ := by
  apply (delta_le R hd).antisymm
  exact delta_le R (D := D⁻¹) (by rw [← hd, inv_smul_smul])

private theorem scale_eq_one {D : VariableChange K} (hd : D • W = V) (hn : W.Δ ≠ 0) :
    valuation K (maximalIdeal R) (D.u : K) = 1 := by
  have he := delta_eq R hd
  rw [← hd, variableChange_Δ, map_mul, map_pow, Units.val_inv_eq_inv_val, map_inv₀] at he
  apply inv_eq_one.mp
  apply (pow_eq_one_iff_of_nonneg zero_le (by decide : 12 ≠ 0)).mp
  apply mul_right_cancel₀ ((Valuation.ne_zero_iff (valuation K (maximalIdeal R))).mpr hn)
  rwa [one_mul]

private theorem lift_unit {u : Kˣ} (hu : valuation K (maximalIdeal R) (u : K) = 1) :
    ∃ t : Rˣ, algebraMap R K t = (u : K) := by
  have hr : (u : K) ∈ (algebraMap R K).range := by
    apply mem_integers_of_valuation_le_one K
    intro v
    have hv : v = maximalIdeal R := by
      apply IsDedekindDomain.HeightOneSpectrum.ext
      exact IsLocalRing.eq_maximalIdeal v.isMaximal
    rw [hv, hu]
  obtain ⟨r, hr⟩ := hr
  have hunit : IsUnit r := by
    apply IsLocalRing.notMem_maximalIdeal.mp
    intro hmem
    have hlt := (valuation_lt_one_iff_mem (K := K) (maximalIdeal R) r).mpr hmem
    change valuation K (maximalIdeal R) (algebraMap R K r) < 1 at hlt
    rw [hr, hu] at hlt
    exact lt_irrefl _ hlt
  exact ⟨hunit.unit, by rw [hunit.unit_spec, hr]⟩

private theorem change_integral_models {D : VariableChange K} (hd : D • W = V) (hn : W.Δ ≠ 0) :
    ∃ T : VariableChange R, T • integralModel R W = integralModel R V := by
  obtain ⟨u, hu⟩ := lift_unit R (scale_eq_one R hd hn)
  obtain ⟨T, hT⟩ := variableChange_integral_of_u_integral hd hu
  refine ⟨T, ?_⟩
  apply WeierstrassCurve.map_injective (IsFractionRing.injective R K)
  change (T • integralModel R W).map (algebraMap R K) = (integralModel R V).map (algebraMap R K)
  rw [← map_variableChange]
  change T.baseChange K • (integralModel R W).baseChange K = (integralModel R V).baseChange K
  rw [hT, baseChange_integralModel_eq, baseChange_integralModel_eq, hd]

private theorem change_mult {D : VariableChange K} (hd : D • W = V) (hn : W.Δ ≠ 0)
    (hm : HasMultiplicativeReduction R W) : HasMultiplicativeReduction R V := by
  refine ⟨by rw [delta_eq R hd]; exact hm.badReduction, ?_⟩
  rw [← hd, variableChange_c₄, map_mul, map_pow, Units.val_inv_eq_inv_val, map_inv₀,
    scale_eq_one R hd hn, inv_one, one_pow, one_mul]
  exact hm.multiplicativeReduction
end Valuations

section Quadratic
open Polynomial
variable {R : Type*} [CommRing R]

/-- The exact polynomial tested by `HasSplitMultiplicativeReduction`, before reduction. -/
private noncomputable def testPoly (W : WeierstrassCurve R) : R[X] :=
  C W.c₄ * X ^ 2 + C (W.a₁ * W.c₄) * X -
    C (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)

/-- Substituting the inverse affine change of slope avoids division by 2 or 3. -/
private theorem testPoly_change (W : WeierstrassCurve R) (T : VariableChange R) :
    (testPoly (T • W)).comp (C (↑T.u⁻¹ : R) * (X - C T.s)) =
      C ((↑T.u⁻¹ : R) ^ 6) * testPoly W := by
  simp only [testPoly, sub_comp, add_comp, mul_comp, pow_comp, C_comp, X_comp]
  simp only [
    variableChange_c₄, variableChange_a₁, variableChange_a₂, variableChange_b₆,
    variableChange_b₂, variableChange_b₄]
  simp only [c₄, map_sub, map_mul, map_add, map_pow, map_ofNat]
  ring

private theorem testPoly_splits_change {k : Type*} [Field k] (f : R →+* k)
    (W : WeierstrassCurve R) (T : VariableChange R)
    (h : ((testPoly W).map f).Splits) : ((testPoly (T • W)).map f).Splits := by
  have eq := congrArg (Polynomial.map f) (testPoly_change W T)
  rw [Polynomial.map_comp] at eq
  have hd : ((C (↑T.u⁻¹ : R) * (X - C T.s)).map f).natDegree = 1 := by
    have hu : f (↑T.u⁻¹ : R) ≠ 0 := (T.u⁻¹.isUnit.map f).ne_zero
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C, natDegree_C_mul hu, natDegree_X_sub_C]
  apply (splits_iff_comp_splits_of_natDegree_eq_one hd).mpr
  rw [eq, Polynomial.map_mul, Polynomial.map_C]
  exact (Splits.C _).mul h
end Quadratic

section Comparison
variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
variable {W V : WeierstrassCurve K} [IsMinimal R W] [IsMinimal R V]

private theorem change_split {D : VariableChange K} (hd : D • W = V) (hn : W.Δ ≠ 0)
    (hs : HasSplitMultiplicativeReduction R W) : HasSplitMultiplicativeReduction R V := by
  have hm := change_mult R hd hn hs.toHasMultiplicativeReduction
  obtain ⟨T, hT⟩ := change_integral_models R hd hn
  refine ⟨?_⟩
  change ((testPoly (integralModel R V)).map (algebraMap R (IsLocalRing.ResidueField R))).Splits
  rw [← hT]
  exact testPoly_splits_change _ _ _ hs.splitMultiplicativeReduction

/-- All three branch tests in `localPolynomial` agree on two isomorphic minimal equations. -/
private theorem compare_tests {D : VariableChange K} (hd : D • W = V) (hn : W.Δ ≠ 0) :
    (HasGoodReduction R V ↔ HasGoodReduction R W) ∧
    (HasMultiplicativeReduction R V ↔ HasMultiplicativeReduction R W) ∧
    (HasSplitMultiplicativeReduction R V ↔ HasSplitMultiplicativeReduction R W) := by
  have he := delta_eq R hd
  have hne : V.Δ ≠ 0 := by
    rw [← Valuation.ne_zero_iff (valuation K (maximalIdeal R)), he, Valuation.ne_zero_iff]
    exact hn
  have hi : D⁻¹ • V = W := by rw [← hd, inv_smul_smul]
  exact ⟨⟨fun h => ⟨he.symm.trans h.goodReduction⟩, fun h => ⟨he.trans h.goodReduction⟩⟩,
    ⟨change_mult R hi hne, change_mult R hd hn⟩,
    ⟨change_split R hi hne, change_split R hd hn⟩⟩

/-- In particular the model selected internally by `localPolynomial` gives the same
three tests as the original minimal elliptic equation. -/
theorem minimal_tests (W : WeierstrassCurve K) [IsMinimal R W] [W.IsElliptic] :
    (HasGoodReduction R (W.minimal R) ↔ HasGoodReduction R W) ∧
    (HasMultiplicativeReduction R (W.minimal R) ↔ HasMultiplicativeReduction R W) ∧
    (HasSplitMultiplicativeReduction R (W.minimal R) ↔ HasSplitMultiplicativeReduction R W) := by
  exact compare_tests R (D := (W.exists_isMinimal R).choose) rfl W.isUnit_Δ.ne_zero
end Comparison
end ECParity
