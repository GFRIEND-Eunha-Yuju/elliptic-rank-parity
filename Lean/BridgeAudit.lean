import Parity.EulerBridge
open ECParity.Euler
#check @ECParity.Euler.parity_of_inputs
#print axioms ECParity.Euler.sign_exists
#print axioms ECParity.Euler.sign_eq
#print axioms ECParity.Euler.sign_unique
#print axioms ECParity.Euler.rootFrom_spec
#print axioms ECParity.Euler.parity_of_inputs

open OAI.NumberTheory OAI.NumberTheory.RankCircuits
example : ∀ (_ : BSD.MainStatement) (m : CompletionExistence)
    (E : WeierstrassCurve ℚ) [E.IsElliptic],
    (-1 : ℂ) ^ Module.finrank ℤ E.toAffine.Point = rootFrom m E := @parity_of_inputs
example : ∀ (_ : BSD.MainStatement) (E : WeierstrassCurve ℚ) [E.IsElliptic] {w : ℂ},
    IsSign E w → (-1 : ℂ) ^ Module.finrank ℤ E.toAffine.Point = w := @sign_eq
