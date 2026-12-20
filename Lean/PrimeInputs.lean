import Local434.Euler
import OAI.NumberTheory.RankCircuits.XL.North.Prime
import Mathlib.Data.Nat.Factorization.Basic

/-! The two rational equations have one exceptional polynomial each.
All local conditions refer to exactly the model used in `localPolynomial`. -/
namespace ECParity.Prime
open WeierstrassCurve Polynomial
open scoped OAI.NumberTheory.RankCircuits.XL

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance : Fact (Nat.Prime 37) := ⟨by decide⟩

/-- Good reduction away from 11 and the coefficient +1 at 11. -/
theorem inputs11 :
    (∀ q : Nat.Primes, q ≠ ⟨11, by decide⟩ →
      HasGoodReduction (PadicInt q.val) (((E11 ℚ).baseChange (Padic q.val)).minimal (PadicInt q.val))) ∧
    (((E11 ℚ).baseChange (Padic 11)).localPolynomial (PadicInt 11) = 1 - C (1 : ℤ) * X) := by
  constructor
  · intro q h
    exact (E11_chosen_reduction q.val).1.mpr (fun he ↦ h (Subtype.ext he))
  · simp only [map_one, one_mul]
    exact E11_localPolynomial

/-- Good reduction away from 37 and the coefficient −1 at 37. -/
theorem inputs37 :
    (∀ q : Nat.Primes, q ≠ ⟨37, by decide⟩ →
      HasGoodReduction (PadicInt q.val) (((E37 ℚ).baseChange (Padic q.val)).minimal (PadicInt q.val))) ∧
    (((E37 ℚ).baseChange (Padic 37)).localPolynomial (PadicInt 37) = 1 - C (-1 : ℤ) * X) := by
  constructor
  · intro q h
    exact (E37_chosen_reduction q.val).1.mpr (fun he ↦ h (Subtype.ext he))
  · simp only [map_neg, map_one, neg_mul, one_mul, sub_neg_eq_add]
    exact E37_localPolynomial

end ECParity.Prime
