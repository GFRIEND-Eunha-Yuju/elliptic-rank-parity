import Local434.Models
import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Two nodes with opposite signs: geometry of the displayed models

The models are exactly `ECParity.E11` and `ECParity.E37` from `Local434.Models`.
We work with the affine and projective equations of those models. The translated
identities hold in rings, so we may substitute formal variables, not just points
of a finite field. Reduction types and minimality are already in `Local434`.
-/

namespace ECParity.PrimeGeometry
open WeierstrassCurve Polynomial

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance : Fact (Nat.Prime 37) := ⟨by decide⟩

section Equations
variable {R : Type*} [CommRing R]

/-- In particular, this identifies each special fibre with the given integral model. -/
theorem E11_fromInt (R : Type*) [CommRing R] :
    (E11 ℤ).map (Int.castRingHom R) = E11 R := by
  simp [E11, WeierstrassCurve.map]

theorem E37_fromInt (R : Type*) [CommRing R] :
    (E37 ℤ).map (Int.castRingHom R) = E37 R := by
  simp [E37, WeierstrassCurve.map]

theorem E11_equation (x y : R) :
    (E11 R).toAffine.Equation x y ↔ y ^ 2 + y = x ^ 3 - x ^ 2 := by
  rw [Affine.equation_iff]
  simp [E11, sub_eq_add_neg]

theorem E37_equation (x y : R) :
    (E37 R).toAffine.Equation x y ↔ y ^ 2 + y = x ^ 3 - x := by
  rw [Affine.equation_iff]
  simp [E37, sub_eq_add_neg]

/-- The intermediate arithmetic in the example is for the integral discriminant. -/
theorem E11_invariants :
    (E11 ℤ).b₂ = -4 ∧ (E11 ℤ).b₄ = 0 ∧ (E11 ℤ).b₆ = 1 ∧ (E11 ℤ).b₈ = -1 ∧
    (E11 ℤ).Δ = 16 - 27 ∧ (E11 ℤ).Δ = -11 := by
  norm_num [E11, Δ, b₂, b₄, b₆, b₈]

theorem E37_invariants :
    (E37 ℤ).b₂ = 0 ∧ (E37 ℤ).b₄ = -2 ∧ (E37 ℤ).b₆ = 1 ∧ (E37 ℤ).b₈ = -1 ∧
    (E37 ℤ).Δ = 64 - 27 ∧ (E37 ℤ).Δ = 37 := by
  norm_num [E37, Δ, b₂, b₄, b₆, b₈]

theorem E11_delta_order : padicValInt 11 (E11 ℤ).Δ = 1 := by
  rw [E11_invariants.2.2.2.2.2]
  exact padicValNat.self (by decide : 1 < 11)

theorem E37_delta_order : padicValInt 37 (E37 ℤ).Δ = 1 := by
  rw [E37_invariants.2.2.2.2.2]
  exact padicValInt.self (by decide : 1 < 37)

theorem E11_partials (x y : R) :
    (E11 R).toAffine.polynomialX.evalEval x y = x * (2 - 3 * x) ∧
    (E11 R).toAffine.polynomialY.evalEval x y = 2 * y + 1 := by
  rw [Affine.evalEval_polynomialX, Affine.evalEval_polynomialY]
  simp [E11]
  ring

theorem E37_partials (x y : R) :
    (E37 R).toAffine.polynomialX.evalEval x y = 1 - 3 * x ^ 2 ∧
    (E37 R).toAffine.polynomialY.evalEval x y = 2 * y + 1 := by
  rw [Affine.evalEval_polynomialX, Affine.evalEval_polynomialY]
  simp [E37]
  ring

/-- Exact translation, including the cubic term, in any characteristic-11 ring. -/
theorem E11_translate [CharP R 11] (u v : R) :
    (E11 R).toAffine.polynomial.evalEval (8 + u) (5 + v) = v ^ 2 - u ^ 2 - u ^ 3 := by
  have hp : (11 : R) = 0 := CharP.cast_eq_zero R 11
  rw [Affine.evalEval_polynomial]
  simp only [E11, toAffine]
  linear_combination (v - 2 * u ^ 2 - 16 * u - 38) * hp

/-- Exact translation, including the cubic term, in any characteristic-37 ring. -/
theorem E37_translate [CharP R 37] (u v : R) :
    (E37 R).toAffine.polynomial.evalEval (5 + u) (18 + v) =
      v ^ 2 - 15 * u ^ 2 - u ^ 3 := by
  have hp : (37 : R) = 0 := CharP.cast_eq_zero R 37
  rw [Affine.evalEval_polynomial]
  simp only [E37, toAffine]
  linear_combination (v - 2 * u + 6) * hp

theorem E11_translated_equation [CharP R 11] (u v : R) :
    (E11 R).toAffine.Equation (8 + u) (5 + v) ↔ v ^ 2 - u ^ 2 - u ^ 3 = 0 := by
  rw [Affine.Equation, E11_translate]

theorem E37_translated_equation [CharP R 37] (u v : R) :
    (E37 R).toAffine.Equation (5 + u) (18 + v) ↔ v ^ 2 - 15 * u ^ 2 - u ^ 3 = 0 := by
  rw [Affine.Equation, E37_translate]
end Equations

section SpecialFibre
variable (p : ℕ) [Fact p.Prime]

/-- Identify the actual minimal reduction, transported through the residue-field
isomorphism, with our constructor. Minimality is supplied, not assumed. -/
theorem E11_specialFiber :
    letI := (E11_reduction p).1
    (((E11 ℚ).baseChange ℚ_[p]).reduction ℤ_[p]).map
      (PadicInt.residueField (p := p)).toRingHom = E11 (ZMod p) := by
  have hm := (E11_reduction p).1
  have hi : integralModel ℤ_[p] ((E11 ℚ).baseChange ℚ_[p]) = E11 ℤ_[p] := by
    apply WeierstrassCurve.map_injective (IsFractionRing.injective ℤ_[p] ℚ_[p])
    exact (baseChange_integralModel_eq ℤ_[p] ((E11 ℚ).baseChange ℚ_[p])).trans (by
      simp [E11, baseChange, WeierstrassCurve.map])
  rw [reduction, hi]
  simp [E11, WeierstrassCurve.map]

theorem E37_specialFiber :
    letI := (E37_reduction p).1
    (((E37 ℚ).baseChange ℚ_[p]).reduction ℤ_[p]).map
      (PadicInt.residueField (p := p)).toRingHom = E37 (ZMod p) := by
  have hm := (E37_reduction p).1
  have hi : integralModel ℤ_[p] ((E37 ℚ).baseChange ℚ_[p]) = E37 ℤ_[p] := by
    apply WeierstrassCurve.map_injective (IsFractionRing.injective ℤ_[p] ℚ_[p])
    exact (baseChange_integralModel_eq ℤ_[p] ((E37 ℚ).baseChange ℚ_[p])).trans (by
      simp [E37, baseChange, WeierstrassCurve.map])
  rw [reduction, hi]
  simp [E37, WeierstrassCurve.map]
end SpecialFibre

section Singularities
variable {K : Type*} [Field K]

private theorem cast_ne (K : Type*) [Field K] (p n : ℕ) [CharP K p] (h : ¬ p ∣ n) :
    (n : K) ≠ 0 := mt (CharP.cast_eq_zero_iff K p n).mp h

/-- All common zeros of the partials, without imposing the curve equation. -/
theorem E11_critical [CharP K 11] (x y : K) :
    (E11 K).toAffine.polynomialX.evalEval x y = 0 ∧
    (E11 K).toAffine.polynomialY.evalEval x y = 0 ↔ (x = 0 ∨ x = 8) ∧ y = 5 := by
  have hp : (11 : K) = 0 := CharP.cast_eq_zero K 11
  have h2 : (2 : K) ≠ 0 := cast_ne K 11 2 (by decide)
  have h3 : (3 : K) ≠ 0 := cast_ne K 11 3 (by decide)
  rw [(E11_partials x y).1, (E11_partials x y).2,
    show 2 - 3 * x = -3 * (x - 8) by linear_combination -2 * hp,
    show 2 * y + 1 = 2 * (y - 5) by linear_combination hp]
  simp only [mul_eq_zero, neg_ne_zero.mpr h3, h2, false_or, sub_eq_zero]

theorem E37_critical [CharP K 37] (x y : K) :
    (E37 K).toAffine.polynomialX.evalEval x y = 0 ∧
    (E37 K).toAffine.polynomialY.evalEval x y = 0 ↔ (x = 5 ∨ x = -5) ∧ y = 18 := by
  have hp : (37 : K) = 0 := CharP.cast_eq_zero K 37
  have h2 : (2 : K) ≠ 0 := cast_ne K 37 2 (by decide)
  have h3 : (3 : K) ≠ 0 := cast_ne K 37 3 (by decide)
  rw [(E37_partials x y).1, (E37_partials x y).2,
    show 1 - 3 * x ^ 2 = -3 * (x ^ 2 - 5 ^ 2) by linear_combination -2 * hp,
    show 2 * y + 1 = 2 * (y - 18) by linear_combination hp]
  simp only [mul_eq_zero, neg_ne_zero.mpr h3, h2, false_or, sub_eq_zero,
    sq_eq_sq_iff_eq_or_eq_neg]

private theorem singular_partials (W : WeierstrassCurve K) (x y : K) :
    W.toAffine.Equation x y ∧ ¬ W.toAffine.Nonsingular x y ↔
    W.toAffine.Equation x y ∧ W.toAffine.polynomialX.evalEval x y = 0 ∧
      W.toAffine.polynomialY.evalEval x y = 0 := by
  apply and_congr_right
  intro he
  simp only [Affine.Nonsingular, he, true_and, not_or, not_not]

/-- The other critical point, (0,5), has nonzero residual 30. -/
theorem E11_singular [CharP K 11] (x y : K) :
    (E11 K).toAffine.Equation x y ∧ ¬ (E11 K).toAffine.Nonsingular x y ↔
      x = 8 ∧ y = 5 := by
  rw [singular_partials, E11_critical]
  constructor
  · rintro ⟨he, hx, rfl⟩
    rcases hx with rfl | rfl
    · rw [E11_equation] at he
      exact (cast_ne K 11 30 (by decide) (by norm_cast; linear_combination he)).elim
    · exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, Or.inr rfl, rfl⟩
    simpa using (E11_translated_equation (0 : K) 0)

/-- The other critical point, (-5,18), has nonzero residual 462. -/
theorem E37_singular [CharP K 37] (x y : K) :
    (E37 K).toAffine.Equation x y ∧ ¬ (E37 K).toAffine.Nonsingular x y ↔
      x = 5 ∧ y = 18 := by
  rw [singular_partials, E37_critical]
  constructor
  · rintro ⟨he, hx, rfl⟩
    rcases hx with rfl | rfl
    · exact ⟨rfl, rfl⟩
    · rw [E37_equation] at he
      exact (cast_ne K 37 462 (by decide) (by norm_cast; linear_combination he)).elim
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, Or.inl rfl, rfl⟩
    simpa using (E37_translated_equation (0 : K) 0)

/-- Exclude all singular points at infinity. The zero tuple is not a projective point. -/
private theorem projective_chart (W : WeierstrassCurve K) (P : Fin 3 → K) :
    P ≠ 0 ∧ W.toProjective.Equation P ∧ ¬ W.toProjective.Nonsingular P ↔
    P 2 ≠ 0 ∧ W.toAffine.Equation (P 0 / P 2) (P 1 / P 2) ∧
      ¬ W.toAffine.Nonsingular (P 0 / P 2) (P 1 / P 2) := by
  by_cases hz : P 2 = 0
  · refine iff_of_false ?_ (fun h => h.1 hz)
    rintro ⟨hne, he, hs⟩
    have hx := Projective.X_eq_zero_of_Z_eq_zero he hz
    have hy : P 1 ≠ 0 := by
      intro h
      apply hne
      funext i
      fin_cases i
      · exact hx
      · exact h
      · exact hz
    apply hs
    rw [Projective.nonsingular_of_Z_eq_zero hz]
    refine ⟨he, Or.inr ?_⟩
    simpa only [hx, zero_pow two_ne_zero, mul_zero, zero_mul, add_zero, sub_zero] using
      pow_ne_zero 2 hy
  · have hne : P ≠ 0 := fun h => hz (congrFun h 2)
    rw [Projective.equation_of_Z_ne_zero hz, Projective.nonsingular_of_Z_ne_zero hz,
      and_iff_right hne, and_iff_right hz]

/-- Exactly the nonzero representatives of [8:5:1], over any extension field. -/
theorem E11_projective_singular [CharP K 11] (P : Fin 3 → K) :
    P ≠ 0 ∧ (E11 K).toProjective.Equation P ∧ ¬ (E11 K).toProjective.Nonsingular P ↔
    P 2 ≠ 0 ∧ P 0 = 8 * P 2 ∧ P 1 = 5 * P 2 := by
  rw [projective_chart, E11_singular]
  exact and_congr_right fun hz => and_congr (div_eq_iff hz) (div_eq_iff hz)

/-- Exactly the nonzero representatives of [5:18:1], over any extension field. -/
theorem E37_projective_singular [CharP K 37] (P : Fin 3 → K) :
    P ≠ 0 ∧ (E37 K).toProjective.Equation P ∧ ¬ (E37 K).toProjective.Nonsingular P ↔
    P 2 ≠ 0 ∧ P 0 = 5 * P 2 ∧ P 1 = 18 * P 2 := by
  rw [projective_chart, E37_singular]
  exact and_congr_right fun hz => and_congr (div_eq_iff hz) (div_eq_iff hz)
end Singularities

section TangentCone
variable {R : Type*} [CommRing R]

/-- Pull the actual model back along the formal line `(a + uX, b + vX)`. -/
noncomputable def linePullback (W : WeierstrassCurve R) (a b u v : R) : R[X] :=
  (W.map (C : R →+* R[X])).toAffine.polynomial.evalEval (C a + C u * X) (C b + C v * X)

/-- The homogeneous quadratic part at `(a,b)`, evaluated on `(u,v)`. -/
noncomputable def quad (W : WeierstrassCurve R) (a b u v : R) : R :=
  (linePullback W a b u v).coeff 2

/-- Nonzero representatives, without excluding the vertical direction in advance. -/
def Direction (W : WeierstrassCurve R) (a b u v : R) : Prop :=
  (u ≠ 0 ∨ v ≠ 0) ∧ quad W a b u v = 0

/-- A polynomial identity, not a test on finitely many values of the parameter. -/
theorem E11_line [CharP R 11] (u v : R) :
    linePullback (E11 R) 8 5 u v = C (v ^ 2 - u ^ 2) * X ^ 2 - C (u ^ 3) * X ^ 3 := by
  have hc : (E11 R).map (C : R →+* R[X]) = E11 R[X] := by simp [E11, WeierstrassCurve.map]
  rw [linePullback, hc, map_ofNat, map_ofNat, E11_translate]
  simp only [map_sub, map_pow]
  ring

theorem E37_line [CharP R 37] (u v : R) :
    linePullback (E37 R) 5 18 u v =
      C (v ^ 2 - 15 * u ^ 2) * X ^ 2 - C (u ^ 3) * X ^ 3 := by
  have hc : (E37 R).map (C : R →+* R[X]) = E37 R[X] := by simp [E37, WeierstrassCurve.map]
  rw [linePullback, hc, map_ofNat, map_ofNat, E37_translate]
  simp only [map_sub, map_mul, map_pow, map_ofNat]
  ring

theorem E11_quad [CharP R 11] (u v : R) : quad (E11 R) 8 5 u v = v ^ 2 - u ^ 2 := by
  simp only [quad, E11_line, coeff_sub, coeff_C_mul_X_pow]
  simp

theorem E37_quad [CharP R 37] (u v : R) : quad (E37 R) 5 18 u v = v ^ 2 - 15 * u ^ 2 := by
  simp only [quad, E37_line, coeff_sub, coeff_C_mul_X_pow]
  simp

theorem E11_factor [CharP R 11] (u v : R) :
    quad (E11 R) 8 5 u v = (v - u) * (v + u) := by
  rw [E11_quad]
  ring

theorem E37_factor [CharP R 37] (r : R) (hr : r ^ 2 = 15) (u v : R) :
    quad (E37 R) 5 18 u v = (v - r * u) * (v + r * u) := by
  rw [E37_quad, ← hr]
  ring
end TangentCone

section Lines
variable {K : Type*} [Field K]

private theorem direction_of_factor (W : WeierstrassCurve K) (a b r u v : K)
    (h : quad W a b u v = (v - r * u) * (v + r * u)) :
    Direction W a b u v ↔ u ≠ 0 ∧ (v = r * u ∨ v = -r * u) := by
  rw [Direction, h, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg, neg_mul]
  refine ⟨fun ⟨hn, hv⟩ => ⟨?_, hv⟩, fun ⟨hu, hv⟩ => ⟨Or.inl hu, hv⟩⟩
  intro hu
  subst u
  simp at hn hv
  exact hn hv

/-- These are the two distinct rational lines, still exhaustive after any extension. -/
theorem E11_directions (K : Type*) [Field K] [CharP K 11] :
    (1 : K) ≠ -1 ∧ ∀ u v : K,
      Direction (E11 K) 8 5 u v ↔ u ≠ 0 ∧ (v = u ∨ v = -u) := by
  constructor
  · intro h
    have h2 : (2 : K) ≠ 0 := cast_ne K 11 2 (by decide)
    exact h2 (by linear_combination h)
  · intro u v
    simpa only [one_mul, neg_mul] using
      direction_of_factor (E11 K) 8 5 1 u v (by simpa only [one_mul] using E11_factor u v)

/-- The five successive residues in the text, including the identification of 36. -/
theorem E37_residues :
    (15 : ZMod 37) ^ 2 = 3 ∧ (15 : ZMod 37) ^ 4 = 9 ∧ (15 : ZMod 37) ^ 8 = 7 ∧
    (15 : ZMod 37) ^ 16 = 12 ∧ (15 : ZMod 37) ^ 18 = 36 ∧ (36 : ZMod 37) = -1 := by
  have h2 : (15 : ZMod 37) ^ 2 = 3 := by decide
  have h4 : (15 : ZMod 37) ^ 4 = 9 := by rw [show 4 = 2 * 2 by rfl, pow_mul, h2]; decide
  have h8 : (15 : ZMod 37) ^ 8 = 7 := by rw [show 8 = 4 * 2 by rfl, pow_mul, h4]; decide
  have h16 : (15 : ZMod 37) ^ 16 = 12 := by rw [show 16 = 8 * 2 by rfl, pow_mul, h8]; decide
  refine ⟨h2, h4, h8, h16, ?_, by decide⟩
  rw [show 18 = 16 + 2 by rfl, pow_add, h16, h2]
  decide

/-- Use the displayed residues and Fermat's theorem rather than enumerating slopes. -/
theorem E37_no_slope (m : ZMod 37) : m ^ 2 ≠ 15 := by
  intro hm
  have hn : m ≠ 0 := by
    intro hz
    rw [hz, zero_pow two_ne_zero] at hm
    exact (by decide : (0 : ZMod 37) ≠ 15) hm
  have hp : m ^ (2 * 18) = 1 := ZMod.pow_card_sub_one_eq_one hn
  rw [pow_mul, hm, E37_residues.2.2.2.2.1, E37_residues.2.2.2.2.2] at hp
  exact (by decide : (-1 : ZMod 37) ≠ 1) hp

/-- Even the vertical line is excluded: the only rational zero is the zero vector. -/
theorem E37_cone_zero_iff (u v : ZMod 37) :
    quad (E37 (ZMod 37)) 5 18 u v = 0 ↔ u = 0 ∧ v = 0 := by
  rw [E37_quad, sub_eq_zero]
  constructor
  · intro he
    by_cases hu : u = 0
    · exact ⟨hu, by simpa [hu] using he⟩
    · apply (E37_no_slope (v / u) _).elim
      rw [div_pow, div_eq_iff (pow_ne_zero 2 hu)]
      exact he
  · rintro ⟨rfl, rfl⟩
    simp

theorem E37_no_direction (u v : ZMod 37) : ¬ Direction (E37 (ZMod 37)) 5 18 u v := by
  rw [Direction, E37_cone_zero_iff]
  rintro ⟨hn, rfl, rfl⟩
  simp at hn

/-- No two homogeneous linear forms over the prime field give this cone, even
as functions. The test vector `(b,-a)` kills the first putative factor. -/
theorem E37_nonsplit :
    ¬ ∃ a b c d : ZMod 37, ∀ u v : ZMod 37,
      quad (E37 (ZMod 37)) 5 18 u v = (a * u + b * v) * (c * u + d * v) := by
  rintro ⟨a, b, c, d, h⟩
  have hb : b = 0 := ((E37_cone_zero_iff b (-a)).mp (by
    rw [h, show a * b + b * -a = 0 by ring, zero_mul])).1
  have h01 := h 0 1
  simp [E37_quad, hb] at h01

/-- Both factors exist and are distinct over every algebraically closed extension. -/
theorem E37_geometric (K : Type*) [Field K] [CharP K 37] [IsAlgClosed K] :
    ∃ r : K, r ^ 2 = 15 ∧ r ≠ -r ∧ ∀ u v : K,
      quad (E37 K) 5 18 u v = (v - r * u) * (v + r * u) ∧
      (Direction (E37 K) 5 18 u v ↔ u ≠ 0 ∧ (v = r * u ∨ v = -r * u)) := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (15 : K) (n := 2) (by decide)
  have h2 : (2 : K) ≠ 0 := cast_ne K 37 2 (by decide)
  have h15 : (15 : K) ≠ 0 := cast_ne K 37 15 (by decide)
  have hd : r ≠ -r := by
    intro he
    have hz : 2 * r = 0 := by linear_combination he
    apply h15
    rw [← hr, (mul_eq_zero.mp hz).resolve_left h2, zero_pow two_ne_zero]
  exact ⟨r, hr, hd, fun u v => ⟨E37_factor r hr u v,
    direction_of_factor (E37 K) 5 18 r u v (E37_factor r hr u v)⟩⟩

/-- In the actual algebraic closure the two slopes are exchanged by Frobenius.
Neither is the image of a base-field element. -/
theorem E37_algebraicClosure :
    let L := AlgebraicClosure (ZMod 37)
    ∃ r : L, r ^ 2 = 15 ∧ r ≠ -r ∧ r ^ 37 = -r ∧ (-r) ^ 37 = r ∧
      (∀ m : ZMod 37, algebraMap (ZMod 37) L m ≠ r ∧ algebraMap (ZMod 37) L m ≠ -r) ∧
      ∀ u v : L, quad (E37 L) 5 18 u v = (v - r * u) * (v + r * u) ∧
        (Direction (E37 L) 5 18 u v ↔ u ≠ 0 ∧ (v = r * u ∨ v = -r * u)) := by
  let L := AlgebraicClosure (ZMod 37)
  let f := algebraMap (ZMod 37) L
  obtain ⟨r, hr, hd, hlines⟩ := E37_geometric L
  have hp : (15 : L) ^ 18 = -1 := by
    simpa only [map_pow, map_ofNat, map_neg, map_one] using
      congrArg f (E37_residues.2.2.2.2.1.trans E37_residues.2.2.2.2.2)
  have hf : r ^ 37 = -r := by
    change r ^ (2 * 18 + 1) = -r
    rw [pow_succ, pow_mul, hr, hp, neg_one_mul]
  have hf' : (-r) ^ 37 = r := by
    rw [(by decide : Odd 37).neg_pow, hf, neg_neg]
  refine ⟨r, hr, hd, hf, hf', ?_, hlines⟩
  intro m
  have hn : (f m) ^ 2 ≠ 15 := by
    intro he
    apply E37_no_slope m
    apply f.injective
    simpa only [map_pow, map_ofNat] using he
  change f m ≠ r ∧ f m ≠ -r
  exact ⟨fun h => hn (by rw [h, hr]), fun h => hn (by rw [h, neg_sq, hr])⟩
end Lines

end ECParity.PrimeGeometry
