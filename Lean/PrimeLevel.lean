import OAI.NumberTheory.RankCircuits.Analytic.HW.Local
import OAI.NumberTheory.RankCircuits.XL.Classic.Stages
import OAI.NumberTheory.RankCircuits.XL.North.Prime

/-! # Recovering a prime level from matched local polynomials

The good-reduction test uses the minimal equation chosen inside `localPolynomial`.
The conclusion concerns the level of the given strong atlas, not an independent
arithmetic definition of the conductor.
-/

namespace ECParity.Prime

open Polynomial OAI.NumberTheory.RankCircuits
open XL.Classic
open scoped XL

private lemma quadraticCoeff (b d : ℤ) :
    (1 - C b * X + C d * X ^ 2).coeff 2 = d := by
  rw [coeff_add, coeff_sub, coeff_C_mul_X, coeff_C_mul_X_pow, coeff_one]
  simp

private lemma linearShape (A : Atlas) (p : Nat.Primes) (a : ℤ)
    (hp : A.poly p = 1 - C a * X) : A.trace p = a ∧ ¬ A.good p := by
  unfold Atlas.poly at hp
  constructor
  · have hc := congrArg (fun P : ℤ[X] => P.coeff 1) hp
    simpa [coeff_C_mul_X, coeff_C_mul_X_pow] using hc
  · intro hg
    have hc := congrArg (fun P : ℤ[X] => P.coeff 2) hp
    rw [quadraticCoeff, Atlas.det, ite_eq_left hg] at hc
    rw [coeff_sub, coeff_C_mul_X, coeff_one] at hc
    have hz : (p.val : ℤ) = 0 := by simpa using hc
    exact (Nat.cast_ne_zero.mpr p.property.ne_zero) hz

/-- For a matching atlas with a single nonconstant linear factor at `p` and
    good reduction elsewhere, recover the trace and all level exponents. -/
theorem primeLevel (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (A : Atlas) (N : ℕ) (a : ℤ)
    (poly : ∀ q : Nat.Primes,
      (E.baseChange (Padic q.val)).localPolynomial (PadicInt q.val) = A.poly q)
    (hn : A.StrongAt N)
    (good : ∀ q : Nat.Primes, q ≠ p →
      ((E.baseChange (Padic q.val)).minimal (PadicInt q.val)).HasGoodReduction (PadicInt q.val))
    (hp : (E.baseChange (Padic p.val)).localPolynomial (PadicInt p.val) = 1 - C a * X)
    (ha : a ≠ 0) :
    A.trace p = a ∧ N.factorization p.val = 1 ∧
      (∀ q : Nat.Primes, q ≠ p → N.factorization q.val = 0) := by
  obtain ⟨ht, hb⟩ := linearShape A p a ((poly p).symm.trans hp)
  refine ⟨ht, (hn.bad p hb).mp (ht ▸ ha), ?_⟩
  intro q hq
  apply (hn.good q).mp
  have he := (poly q).symm
  rw [Atlas.poly, WeierstrassCurve.localPolynomial, ite_eq_left (good q hq), HW.res_card] at he
  have hc := congrArg (fun P : ℤ[X] => P.coeff 2) he
  rw [quadraticCoeff, quadraticCoeff] at hc
  by_contra hbad
  rw [Atlas.det, ite_eq_right hbad] at hc
  exact (Nat.cast_ne_zero.mpr q.property.ne_zero) hc.symm

/-- The positive level is the prime itself, by uniqueness of factorization. -/
theorem primeLevel_eq (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (A : Atlas) (N : ℕ) (a : ℤ)
    (poly : ∀ q : Nat.Primes,
      (E.baseChange (Padic q.val)).localPolynomial (PadicInt q.val) = A.poly q)
    (hn : A.StrongAt N)
    (good : ∀ q : Nat.Primes, q ≠ p →
      ((E.baseChange (Padic q.val)).minimal (PadicInt q.val)).HasGoodReduction (PadicInt q.val))
    (hp : (E.baseChange (Padic p.val)).localPolynomial (PadicInt p.val) = 1 - C a * X)
    (ha : a ≠ 0) : N = p.val := by
  obtain ⟨_, h1, h0⟩ := primeLevel E p A N a poly hn good hp ha
  refine Nat.eq_of_factorization_eq hn.pos.ne' p.property.ne_zero fun k => ?_
  by_cases he : k = p.val
  · subst k
    exact h1.trans p.property.factorization_self.symm
  rw [p.property.factorization, Finsupp.single_eq_of_ne he]
  by_cases hk : k.Prime
  · exact h0 ⟨k, hk⟩ (fun h => he (congrArg Subtype.val h))
  · exact Nat.factorization_eq_zero_of_not_prime N hk

end ECParity.Prime
