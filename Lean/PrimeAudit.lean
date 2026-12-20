import PrimeOrders

open ECParity ECParity.Euler ECParity.Prime OAI.NumberTheory.RankCircuits
open scoped XL
open Polynomial

example : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (a : ℤ),
    (∀ q : Nat.Primes, q ≠ p →
      ((E.baseChange (Padic q.val)).minimal (PadicInt q.val)).HasGoodReduction (PadicInt q.val)) →
    (E.baseChange (Padic p.val)).localPolynomial (PadicInt p.val) = 1 - C a * X → a ≠ 0 →
    ∃ L Λ : ℂ → ℂ, IsCompletedTuple E (L, Λ, p.val, (a : ℂ)) := @primeCompletion
example : ∃ L Λ : ℂ → ℂ, IsCompletedTuple (E11 ℚ) (L, Λ, 11, 1) := @completion11
example : ∃ L Λ : ℂ → ℂ, IsCompletedTuple (E37 ℚ) (L, Λ, 37, -1) := @completion37
example : @rootNumber (E11 ℚ) E11_elliptic = 1 := @sign11
example : @rootNumber (E37 ℚ) E37_elliptic = -1 := @sign37
example : ∀ d, IsCompletedTuple (E11 ℚ) d → d.2.2 = (11, 1) := @scaleSign11
example : ∀ d, IsCompletedTuple (E37 ℚ) d → d.2.2 = (37, -1) := @scaleSign37
example : ∀ {L : ℂ → ℂ}, HW.IsLFunction (E11 ℚ) L →
    ∃ n : ℕ, analyticOrderAt L 1 = n ∧ Even n := @order11
example : ∀ {L : ℂ → ℂ}, HW.IsLFunction (E37 ℚ) L →
    ∃ n : ℕ, analyticOrderAt L 1 = n ∧ Odd n := @order37
example : ∀ {L : ℂ → ℂ}, HW.IsLFunction (E37 ℚ) L → L 1 = 0 := @centralZero37

#check @primeForm
#check @primeCompletion
#check @identifyCompletion
#check @sign11
#check @sign37
#print axioms ECParity.Prime.inputs11
#print axioms ECParity.Prime.inputs37
#print axioms ECParity.Prime.primeForm
#print axioms ECParity.Prime.primeCompletion
#print axioms ECParity.Prime.identifyCompletion
#print axioms ECParity.Prime.completion11
#print axioms ECParity.Prime.completion37
#print axioms ECParity.Prime.sign11
#print axioms ECParity.Prime.sign37
#print axioms ECParity.Prime.scaleSign11
#print axioms ECParity.Prime.scaleSign37
#print axioms ECParity.Prime.order11
#print axioms ECParity.Prime.order37
#print axioms ECParity.Prime.centralZero37
