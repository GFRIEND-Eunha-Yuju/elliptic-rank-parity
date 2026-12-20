import PrimeGeometry
import Local434.Split

/-!
# Signature and dependency audit for the two nodes

The only model constructors are from `Local434.Models`. Print the definitions
used to extract the cone, and the types and transitive dependencies of every
public theorem. The examples at the end pin down the intended specializations.
The existing classification theorems are inspected, not proved again here.
-/

#print ECParity.E11
#print axioms ECParity.E11
#print ECParity.E37
#print axioms ECParity.E37
#print ECParity.PrimeGeometry.linePullback
#print axioms ECParity.PrimeGeometry.linePullback
#print ECParity.PrimeGeometry.quad
#print axioms ECParity.PrimeGeometry.quad
#print ECParity.PrimeGeometry.Direction
#print axioms ECParity.PrimeGeometry.Direction

/- Previously established results on these very same rational models. -/
#check ECParity.E11_reduction
#print axioms ECParity.E11_reduction
#check ECParity.E37_reduction
#print axioms ECParity.E37_reduction
#check ECParity.E11_baseChange_split
#print axioms ECParity.E11_baseChange_split
#check ECParity.E37_baseChange_nonsplit
#print axioms ECParity.E37_baseChange_nonsplit

/- Scalar extension, equations, integral invariants and orders. -/
#check ECParity.PrimeGeometry.E11_fromInt
#print axioms ECParity.PrimeGeometry.E11_fromInt
#check ECParity.PrimeGeometry.E37_fromInt
#print axioms ECParity.PrimeGeometry.E37_fromInt
#check ECParity.PrimeGeometry.E11_equation
#print axioms ECParity.PrimeGeometry.E11_equation
#check ECParity.PrimeGeometry.E37_equation
#print axioms ECParity.PrimeGeometry.E37_equation
#check ECParity.PrimeGeometry.E11_invariants
#print axioms ECParity.PrimeGeometry.E11_invariants
#check ECParity.PrimeGeometry.E37_invariants
#print axioms ECParity.PrimeGeometry.E37_invariants
#check ECParity.PrimeGeometry.E11_delta_order
#print axioms ECParity.PrimeGeometry.E11_delta_order
#check ECParity.PrimeGeometry.E37_delta_order
#print axioms ECParity.PrimeGeometry.E37_delta_order

/- Partials and translations over commutative rings. -/
#check ECParity.PrimeGeometry.E11_partials
#print axioms ECParity.PrimeGeometry.E11_partials
#check ECParity.PrimeGeometry.E37_partials
#print axioms ECParity.PrimeGeometry.E37_partials
#check ECParity.PrimeGeometry.E11_translate
#print axioms ECParity.PrimeGeometry.E11_translate
#check ECParity.PrimeGeometry.E37_translate
#print axioms ECParity.PrimeGeometry.E37_translate
#check ECParity.PrimeGeometry.E11_translated_equation
#print axioms ECParity.PrimeGeometry.E11_translated_equation
#check ECParity.PrimeGeometry.E37_translated_equation
#print axioms ECParity.PrimeGeometry.E37_translated_equation

/- Actual reductions transported from the residue field. -/
#check ECParity.PrimeGeometry.E11_specialFiber
#print axioms ECParity.PrimeGeometry.E11_specialFiber
#check ECParity.PrimeGeometry.E37_specialFiber
#print axioms ECParity.PrimeGeometry.E37_specialFiber

/- Critical loci and singular loci over arbitrary extension fields. -/
#check ECParity.PrimeGeometry.E11_critical
#print axioms ECParity.PrimeGeometry.E11_critical
#check ECParity.PrimeGeometry.E37_critical
#print axioms ECParity.PrimeGeometry.E37_critical
#check ECParity.PrimeGeometry.E11_singular
#print axioms ECParity.PrimeGeometry.E11_singular
#check ECParity.PrimeGeometry.E37_singular
#print axioms ECParity.PrimeGeometry.E37_singular
#check ECParity.PrimeGeometry.E11_projective_singular
#print axioms ECParity.PrimeGeometry.E11_projective_singular
#check ECParity.PrimeGeometry.E37_projective_singular
#print axioms ECParity.PrimeGeometry.E37_projective_singular

/- Formal pullbacks, quadratic coefficients and factorization. -/
#check ECParity.PrimeGeometry.E11_line
#print axioms ECParity.PrimeGeometry.E11_line
#check ECParity.PrimeGeometry.E37_line
#print axioms ECParity.PrimeGeometry.E37_line
#check ECParity.PrimeGeometry.E11_quad
#print axioms ECParity.PrimeGeometry.E11_quad
#check ECParity.PrimeGeometry.E37_quad
#print axioms ECParity.PrimeGeometry.E37_quad
#check ECParity.PrimeGeometry.E11_factor
#print axioms ECParity.PrimeGeometry.E11_factor
#check ECParity.PrimeGeometry.E37_factor
#print axioms ECParity.PrimeGeometry.E37_factor

/- Rational directions and the algebraic closure. -/
#check ECParity.PrimeGeometry.E11_directions
#print axioms ECParity.PrimeGeometry.E11_directions
#check ECParity.PrimeGeometry.E37_residues
#print axioms ECParity.PrimeGeometry.E37_residues
#check ECParity.PrimeGeometry.E37_no_slope
#print axioms ECParity.PrimeGeometry.E37_no_slope
#check ECParity.PrimeGeometry.E37_cone_zero_iff
#print axioms ECParity.PrimeGeometry.E37_cone_zero_iff
#check ECParity.PrimeGeometry.E37_no_direction
#print axioms ECParity.PrimeGeometry.E37_no_direction
#check ECParity.PrimeGeometry.E37_nonsplit
#print axioms ECParity.PrimeGeometry.E37_nonsplit
#check ECParity.PrimeGeometry.E37_geometric
#print axioms ECParity.PrimeGeometry.E37_geometric
#check ECParity.PrimeGeometry.E37_algebraicClosure
#print axioms ECParity.PrimeGeometry.E37_algebraicClosure

namespace ECParity.PrimeGeometry.Audit
open WeierstrassCurve

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance : Fact (Nat.Prime 37) := ⟨by decide⟩

/- Type checks against the displayed equations, including both signs of Δ. -/
example (x y : ℤ) : (E11 ℤ).toAffine.Equation x y ↔ y ^ 2 + y = x ^ 3 - x ^ 2 :=
  E11_equation x y
example (x y : ℤ) : (E37 ℤ).toAffine.Equation x y ↔ y ^ 2 + y = x ^ 3 - x :=
  E37_equation x y
example : (E11 ℤ).b₂ = -4 ∧ (E11 ℤ).b₄ = 0 ∧ (E11 ℤ).b₆ = 1 ∧ (E11 ℤ).b₈ = -1 ∧
    (E11 ℤ).Δ = 16 - 27 ∧ (E11 ℤ).Δ = -11 := E11_invariants
example : (E37 ℤ).b₂ = 0 ∧ (E37 ℤ).b₄ = -2 ∧ (E37 ℤ).b₆ = 1 ∧ (E37 ℤ).b₈ = -1 ∧
    (E37 ℤ).Δ = 64 - 27 ∧ (E37 ℤ).Δ = 37 := E37_invariants
example : padicValInt 11 (E11 ℤ).Δ = 1 := E11_delta_order
example : padicValInt 37 (E37 ℤ).Δ = 1 := E37_delta_order

/- At the bad primes the residue-field models really are these two constructors. -/
example :
    letI := (E11_reduction 11).1
    (((E11 ℚ).baseChange ℚ_[11]).reduction ℤ_[11]).map
      (PadicInt.residueField (p := 11)).toRingHom = E11 (ZMod 11) := E11_specialFiber 11
example :
    letI := (E37_reduction 37).1
    (((E37 ℚ).baseChange ℚ_[37]).reduction ℤ_[37]).map
      (PadicInt.residueField (p := 37)).toRingHom = E37 (ZMod 37) := E37_specialFiber 37

/- The singularity tests do not assume that the input points lie on the curve. -/
example {K : Type*} [Field K] [CharP K 11] (x y : K) :
    (E11 K).toAffine.Equation x y ∧ ¬ (E11 K).toAffine.Nonsingular x y ↔ x = 8 ∧ y = 5 :=
  E11_singular x y
example {K : Type*} [Field K] [CharP K 37] (x y : K) :
    (E37 K).toAffine.Equation x y ∧ ¬ (E37 K).toAffine.Nonsingular x y ↔ x = 5 ∧ y = 18 :=
  E37_singular x y
example {K : Type*} [Field K] [CharP K 11] (P : Fin 3 → K) :
    P ≠ 0 ∧ (E11 K).toProjective.Equation P ∧ ¬ (E11 K).toProjective.Nonsingular P ↔
    P 2 ≠ 0 ∧ P 0 = 8 * P 2 ∧ P 1 = 5 * P 2 := E11_projective_singular P
example {K : Type*} [Field K] [CharP K 37] (P : Fin 3 → K) :
    P ≠ 0 ∧ (E37 K).toProjective.Equation P ∧ ¬ (E37 K).toProjective.Nonsingular P ↔
    P 2 ≠ 0 ∧ P 0 = 5 * P 2 ∧ P 1 = 18 * P 2 := E37_projective_singular P

/- Check the two translations and the entire cone on each prime field. -/
example (u v : ZMod 11) : (E11 (ZMod 11)).toAffine.Equation (8 + u) (5 + v) ↔
    v ^ 2 - u ^ 2 - u ^ 3 = 0 := E11_translated_equation u v
example (u v : ZMod 37) : (E37 (ZMod 37)).toAffine.Equation (5 + u) (18 + v) ↔
    v ^ 2 - 15 * u ^ 2 - u ^ 3 = 0 := E37_translated_equation u v
example (u v : ZMod 11) : (linePullback (E11 (ZMod 11)) 8 5 u v).coeff 2 =
    (v - u) * (v + u) := E11_factor u v
example (u v : ZMod 37) : (linePullback (E37 (ZMod 37)) 5 18 u v).coeff 2 =
    v ^ 2 - 15 * u ^ 2 := E37_quad u v
example : (1 : ZMod 11) ≠ -1 ∧ ∀ u v : ZMod 11,
    Direction (E11 (ZMod 11)) 8 5 u v ↔ u ≠ 0 ∧ (v = u ∨ v = -u) := E11_directions (ZMod 11)
example : (15 : ZMod 37) ^ 2 = 3 ∧ (15 : ZMod 37) ^ 4 = 9 ∧ (15 : ZMod 37) ^ 8 = 7 ∧
    (15 : ZMod 37) ^ 16 = 12 ∧ (15 : ZMod 37) ^ 18 = 36 ∧ (36 : ZMod 37) = -1 := E37_residues
example (u v : ZMod 37) : ¬ Direction (E37 (ZMod 37)) 5 18 u v := E37_no_direction u v
example : ¬ ∃ a b c d : ZMod 37, ∀ u v : ZMod 37,
    quad (E37 (ZMod 37)) 5 18 u v = (a * u + b * v) * (c * u + d * v) := E37_nonsplit

/- No root or factorization hypothesis is needed in either algebraic closure. -/
example :
    let L := AlgebraicClosure (ZMod 11)
    (1 : L) ≠ -1 ∧ ∀ u v : L, Direction (E11 L) 8 5 u v ↔ u ≠ 0 ∧ (v = u ∨ v = -u) :=
  E11_directions (AlgebraicClosure (ZMod 11))
example :
    let L := AlgebraicClosure (ZMod 37)
    ∃ r : L, r ^ 2 = 15 ∧ r ≠ -r ∧ r ^ 37 = -r ∧ (-r) ^ 37 = r ∧
      (∀ m : ZMod 37, algebraMap (ZMod 37) L m ≠ r ∧ algebraMap (ZMod 37) L m ≠ -r) ∧
      ∀ u v : L, quad (E37 L) 5 18 u v = (v - r * u) * (v + r * u) ∧
        (Direction (E37 L) 5 18 u v ↔ u ≠ 0 ∧ (v = r * u ∨ v = -r * u)) :=
  E37_algebraicClosure

end ECParity.PrimeGeometry.Audit
