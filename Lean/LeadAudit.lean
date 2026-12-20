import PrimeLead

open scoped OAI.NumberTheory.RankCircuits.XL

open OAI.NumberTheory.RankCircuits.XL.Classic

-- Check the entire function type, with no assembly instances in scope here.
example : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
    ∃ A : Atlas, (∀ q : Nat.Primes,
      (E.baseChange (Padic q.val)).localPolynomial (PadicInt q.val) = A.poly q) ∧
      A.Pervasive ∧ ∃ (N : ℕ) (_ : NeZero N) (f : Music),
        A.StrongAt N ∧ Music.Lead A N f ∧ f ≠ 0 :=
  @ECParity.Prime.matchedLead

#check @ECParity.Prime.matchedLead
#print axioms ECParity.Prime.matchedLead
