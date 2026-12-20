import Local434.Models

/-! # The native split test on the two rational equations

The polynomial of `HasSplitMultiplicativeReduction` is tested in the residue field,
transported to `ZMod` by a ring equivalence, not in an algebraic closure.
-/
namespace ECParity
open WeierstrassCurve Polynomial

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance : Fact (Nat.Prime 37) := ⟨by decide⟩

private theorem integralModel_eq_of_baseChange {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℚ_[p])
    [WeierstrassCurve.IsIntegral ℤ_[p] W] (I : WeierstrassCurve ℤ_[p])
    (h : I.baseChange ℚ_[p] = W) : integralModel ℤ_[p] W = I := by
  apply WeierstrassCurve.map_injective (IsFractionRing.injective ℤ_[p] ℚ_[p])
  exact (baseChange_integralModel_eq ℤ_[p] W).trans h.symm

private theorem splits_iff_map_equiv {K L : Type*} [Field K] [Field L] (e : K ≃+* L) (f : K[X]) :
    f.Splits ↔ (f.map (e : K →+* L)).Splits := by
  refine ⟨fun h => h.map (e : K →+* L), fun h => ?_⟩
  have h' := h.map (e.symm : L →+* K)
  rwa [Polynomial.map_map, RingEquiv.symm_comp, Polynomial.map_id] at h'

private theorem split11 : (C (16 : ZMod 11) * X ^ 2 - C 38).Splits := by
  have hfac : C (16 : ZMod 11) * X ^ 2 - C 38 = C 16 * (X - C 1) * (X - C (-1)) := by
    rw [show (38 : ZMod 11) = 16 by decide, map_neg, map_one]
    ring
  rw [hfac]
  exact ((Splits.C 16).mul (Splits.X_sub_C 1)).mul (Splits.X_sub_C (-1))

private theorem nonsplit37 : ¬ (C (48 : ZMod 37) * X ^ 2 - C 54).Splits := by
  have hfac : C (48 : ZMod 37) * X ^ 2 - C 54 = C 48 * (X ^ 2 - C 15) := by
    rw [show (54 : ZMod 37) = 48 * 15 by decide, map_mul, mul_sub]
  rw [hfac]
  intro hs
  have hu : (48 : ZMod 37) ≠ 0 := by decide
  obtain ⟨m, hm⟩ := hs.exists_eval_eq_zero (by
    rw [degree_C_mul hu, degree_X_pow_sub_C (by decide : 0 < 2)]
    norm_num)
  rw [eval_mul, eval_C, eval_sub, eval_pow, eval_X, eval_C] at hm
  have hl : ∀ x : ZMod 37, x ^ 2 ≠ 15 := by decide
  exact hl m (sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hu))

/-- Split multiplicative reduction of the base change from ℚ at 11. -/
theorem E11_baseChange_split :
    HasSplitMultiplicativeReduction ℤ_[11] ((E11 ℚ).baseChange ℚ_[11]) := by
  have hm := (E11_reduction 11).2.2.mpr rfl
  refine ⟨?_⟩
  have hi := integralModel_eq_of_baseChange ((E11 ℚ).baseChange ℚ_[11]) (E11 ℤ_[11]) (by
    simp [baseChange, WeierstrassCurve.map, E11])
  rw [hi, splits_iff_map_equiv PadicInt.residueField, Polynomial.map_map]
  norm_num [E11, c₄, b₂, b₄, b₆, map_ofNat]
  simpa only [map_ofNat] using split11

/-- Multiplicative but not split for the base change from ℚ at 37. -/
theorem E37_baseChange_nonsplit :
    HasMultiplicativeReduction ℤ_[37] ((E37 ℚ).baseChange ℚ_[37]) ∧
    ¬ HasSplitMultiplicativeReduction ℤ_[37] ((E37 ℚ).baseChange ℚ_[37]) := by
  refine ⟨(E37_reduction 37).2.2.mpr rfl, fun hs => ?_⟩
  have h := hs.splitMultiplicativeReduction
  have hi := integralModel_eq_of_baseChange ((E37 ℚ).baseChange ℚ_[37]) (E37 ℤ_[37]) (by
    simp [baseChange, WeierstrassCurve.map, E37])
  rw [hi, splits_iff_map_equiv PadicInt.residueField, Polynomial.map_map] at h
  norm_num [E37, c₄, b₂, b₄, b₆, map_ofNat] at h
  apply nonsplit37
  simpa only [map_ofNat] using h
end ECParity
