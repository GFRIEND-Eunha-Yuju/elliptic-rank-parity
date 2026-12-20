import OAI.NumberTheory.RankCircuits.Arithmetic
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace ECParity.Nonzero
open OAI.NumberTheory.RankCircuits Polynomial

private theorem card_bound {K : Type} [Field K] [Finite K] (W : WeierstrassCurve K) :
    Nat.card W.toAffine.Point ≤ Nat.card K ^ 2 + 1 := by
  classical
  let pts := {xy : K × K // W.toAffine.Nonsingular xy.1 xy.2}
  rw [Nat.card_congr (WeierstrassCurve.Affine.nonsingularPointEquiv _)]
  change Nat.card (Option pts) ≤ _
  let := Fintype.ofFinite K
  have h := Nat.card_le_card_of_injective (fun t : pts ↦ t.val) Subtype.val_injective
  rw [Nat.card_prod] at h
  simpa [Nat.card_eq_fintype_card, pow_two] using Nat.add_le_add_right h 1

private def den (E : WeierstrassCurve ℚ) (p : Nat.Primes) : ℂ :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  ((E.baseChange (Padic p.val)).localPolynomial (PadicInt p.val)).eval₂ (Int.castRingHom ℂ)
    ((p.val : ℂ) ^ (-(5 : ℂ)))

private theorem den_bound (E : WeierstrassCurve ℚ) (p : Nat.Primes) :
    ‖den E p - 1‖ ≤ 2 * (1 / (p.val : ℝ) ^ 3) := by
  let : Fact p.val.Prime := ⟨p.property⟩
  have hc : Nat.card (IsLocalRing.ResidueField (PadicInt p.val)) = p.val :=
    (Nat.card_congr PadicInt.residueField.toEquiv).trans (Nat.card_zmod _)
  let : Finite (IsLocalRing.ResidueField (PadicInt p.val)) :=
    Nat.finite_of_card_ne_zero (hc.symm ▸ p.property.ne_zero)
  have hp : (2 : ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
  have hz : ‖(p.val : ℂ) ^ (-(5 : ℂ))‖ = ((p.val : ℝ) ^ 5)⁻¹ := by
    rw [Complex.norm_natCast_cpow_of_pos p.property.pos, Complex.neg_re]
    norm_num [Real.rpow_neg]
  have hp0 : (0 : ℝ) < p.val := by linarith
  have hzle : ((p.val : ℝ) ^ 5)⁻¹ ≤ 2 * (1 / (p.val : ℝ) ^ 3) := by
    field_simp
    nlinarith
  unfold den WeierstrassCurve.localPolynomial
  rw [hc]
  split
  · let W := ((E.baseChange (Padic p.val)).minimal (PadicInt p.val)).reduction (PadicInt p.val)
    have h := card_bound W
    rw [hc] at h
    simp only [eval₂_add, eval₂_sub, eval₂_one, eval₂_mul, eval₂_C, eval₂_X, eval₂_pow]
    have ha : |(p.val : ℝ) + 1 - (Nat.card W.toAffine.Point : ℝ)| ≤ (p.val : ℝ) ^ 2 := by
      have h' : (Nat.card W.toAffine.Point : ℝ) ≤ (p.val : ℝ) ^ 2 + 1 := by exact_mod_cast h
      rw [abs_le]
      constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.card W.toAffine.Point)]
    rw [show ∀ a b : ℂ, 1 - a + b - 1 = -a + b from fun a b ↦ by ring]
    apply (norm_add_le _ _).trans
    simp only [norm_neg, norm_mul, norm_pow, hz, Int.coe_castRingHom, Complex.norm_intCast]
    simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_one, Nat.abs_cast]
    rw [two_mul]
    apply add_le_add
    · refine (mul_le_mul_of_nonneg_right ha (show 0 ≤ ((p.val : ℝ) ^ 5)⁻¹ by positivity)).trans ?_
      field_simp
      exact le_rfl
    · field_simp
      exact one_le_pow₀ (show (1 : ℝ) ≤ p.val by linarith)
  · split
    · rw [eval₂_sub, eval₂_one, eval₂_X, sub_right_comm, sub_self, zero_sub, norm_neg, hz]
      exact hzle
    · split
      · rw [eval₂_add, eval₂_one, eval₂_X, add_sub_cancel_left, hz]
        exact hzle
      · rw [eval₂_one, sub_self, norm_zero]
        positivity

/-- A witness for nonvanishing obtained directly from the all-prime Euler product. -/
theorem euler_five {E : WeierstrassCurve ℚ} {L : ℂ → ℂ} (he : HW.Euler E L) : L 5 ≠ 0 := by
  have hs : Summable (fun p : Nat.Primes ↦ 2 * (1 / (p.val : ℝ) ^ 3)) :=
    ((Real.summable_one_div_nat_pow.mpr (show 1 < 3 by decide)).subtype Nat.Prime).mul_left 2
  have hd : Summable (fun p ↦ den E p - 1) := .of_norm_bounded hs (den_bound E)
  have hm : Multipliable (den E) := by
    simpa only [add_sub_cancel] using Complex.multipliable_one_add_of_summable hd
  have hne (p : Nat.Primes) : den E p ≠ 0 := by
    intro h
    have hb := den_bound E p
    rw [h, zero_sub, norm_neg, norm_one] at hb
    have hp : (2 : ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
    have hp0 : (0 : ℝ) < p.val := by linarith
    field_simp at hb
    nlinarith [show (2 : ℝ)^3 ≤ (p.val : ℝ)^3 by gcongr]
  have hprod : HasProd (fun _ : Nat.Primes ↦ (1 : ℂ)) (L 5 * ∏' p, den E p) := by
    apply ((he 5 (by norm_num)).mul hm.hasProd).congr_fun
    intro p
    exact (inv_mul_cancel₀ (hne p)).symm
  intro h
  have hz := hprod.unique hasProd_one
  simp [h] at hz

/-- Finite order follows from the analytic identity theorem, without a rank input. -/
theorem order_ne_top {E : WeierstrassCurve ℚ} {L : ℂ → ℂ} (h : HW.IsLFunction E L) :
    analyticOrderAt L 1 ≠ ⊤ := by
  intro ht
  have e : L = fun _ ↦ 0 := AnalyticOnNhd.eq_of_eventuallyEq (fun z _ ↦ h.1.analyticAt z)
    (fun _ _ ↦ analyticAt_const) (analyticOrderAt_eq_top.mp ht)
  exact euler_five h.2 (congrFun e 5)

theorem finite_order {E : WeierstrassCurve ℚ} {L : ℂ → ℂ} (h : HW.IsLFunction E L) :
    ∃ a : ℕ, analyticOrderAt L 1 = a := by
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp (order_ne_top h)
  exact ⟨a, ha.symm⟩

/-- A Hasse–Weil function is not the zero function. -/
theorem not_identically_zero {E : WeierstrassCurve ℚ} {L : ℂ → ℂ} (h : HW.IsLFunction E L) :
    L ≠ 0 := fun e ↦ euler_five h.2 (congrFun e 5)

end ECParity.Nonzero
