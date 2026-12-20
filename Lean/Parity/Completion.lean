import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-! # Completion and meromorphic order at the central point -/

namespace ECParity

/-- The conductor and archimedean factors for completion. -/
noncomputable def gammaFactor (N : ℕ) (s : ℂ) : ℂ :=
  (N : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s

/-- Completion of a complex function with conductor `N`. -/
noncomputable def completed (N : ℕ) (L : ℂ → ℂ) (s : ℂ) : ℂ :=
  gammaFactor N s * L s

private theorem two_pi_ne_zero : 2 * (Real.pi : ℂ) ≠ 0 :=
  mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)

private theorem analyticAt_const_cpow {a : ℂ} {f : ℂ → ℂ} (ha : a ≠ 0)
    (hf : AnalyticAt ℂ f 1) : AnalyticAt ℂ (fun s ↦ a ^ f s) 1 := by
  simp only [Complex.cpow_def_of_ne_zero ha]
  exact ((analyticAt_const (v := Complex.log a)).fun_mul hf).cexp

/-- No pole of `Gamma` meets the open right half-plane. -/
private theorem analyticAt_Gamma_one : AnalyticAt ℂ Complex.Gamma 1 := by
  have hd : DifferentiableOn ℂ Complex.Gamma {s : ℂ | 0 < s.re} := by
    intro s hs
    change 0 < s.re at hs
    apply DifferentiableAt.differentiableWithinAt
    apply Complex.differentiableAt_Gamma
    rintro m rfl
    rw [Complex.neg_re, Complex.natCast_re] at hs
    exact (not_lt_of_ge (neg_nonpos.mpr (Nat.cast_nonneg m))) hs
  exact hd.analyticAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp))

/-- The completing factor is analytic at the central point for positive conductor. -/
theorem gammaFactor_analyticAt {N : ℕ} (hN : 0 < N) : AnalyticAt ℂ (gammaFactor N) 1 := by
  have hi : AnalyticAt ℂ (fun s : ℂ ↦ s) 1 := analyticAt_id
  have h₁ := analyticAt_const_cpow (Nat.cast_ne_zero.mpr hN.ne') (hi.div_const (c := 2))
  have h₂ := analyticAt_const_cpow two_pi_ne_zero hi.fun_neg
  exact (h₁.fun_mul h₂).fun_mul analyticAt_Gamma_one

/-- The completing factor does not vanish at the central point. -/
theorem gammaFactor_ne_zero {N : ℕ} (hN : 0 < N) : gammaFactor N 1 ≠ 0 := by
  unfold gammaFactor
  rw [Complex.Gamma_one, mul_one]
  exact mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl (Nat.cast_ne_zero.mpr hN.ne')))
    (Complex.cpow_ne_zero_iff.mpr (.inl two_pi_ne_zero))

/-- Completion preserves meromorphicity at the central point. -/
theorem completed_meromorphicAt {N : ℕ} {L : ℂ → ℂ} (hN : 0 < N) (hL : MeromorphicAt L 1) :
    MeromorphicAt (completed N L) 1 :=
  (gammaFactor_analyticAt hN).meromorphicAt.mul hL

/-- Completion preserves meromorphic order, including poles and infinite order. -/
theorem completed_order {N : ℕ} {L : ℂ → ℂ} (hN : 0 < N) (hL : MeromorphicAt L 1) :
    meromorphicOrderAt (completed N L) 1 = meromorphicOrderAt L 1 := by
  have ha := gammaFactor_analyticAt hN
  change meromorphicOrderAt (gammaFactor N * L) 1 = _
  rw [meromorphicOrderAt_mul ha.meromorphicAt hL, ha.meromorphicOrderAt_eq,
    analyticOrderAt_eq_zero.mpr (.inr (gammaFactor_ne_zero hN))]
  simp

end ECParity
