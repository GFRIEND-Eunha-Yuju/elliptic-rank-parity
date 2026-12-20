import PrimeLevel

open Polynomial OAI.NumberTheory.RankCircuits
open XL.Classic
open scoped XL

#check ECParity.Prime.primeLevel
#check ECParity.Prime.primeLevel_eq

-- Check both applications against the caller's native local-model hypotheses.
example (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (A : Atlas) (N : ℕ) (a : ℤ)
    (poly : ∀ q : Nat.Primes,
      (E.baseChange (Padic q.val)).localPolynomial (PadicInt q.val) = A.poly q)
    (hn : A.StrongAt N)
    (good : ∀ q : Nat.Primes, q ≠ p → WeierstrassCurve.HasGoodReduction (PadicInt q.val)
      ((E.baseChange (Padic q.val)).minimal (PadicInt q.val)))
    (hp : (E.baseChange (Padic p.val)).localPolynomial (PadicInt p.val) = 1 - C a * X)
    (ha : a ≠ 0) :
    (A.trace p = a ∧ N.factorization p.val = 1 ∧
      (∀ q : Nat.Primes, q ≠ p → N.factorization q.val = 0)) ∧ N = p.val :=
  ⟨ECParity.Prime.primeLevel E p A N a poly hn good hp ha,
    ECParity.Prime.primeLevel_eq E p A N a poly hn good hp ha⟩

#print axioms ECParity.Prime.primeLevel
#print axioms ECParity.Prime.primeLevel_eq
