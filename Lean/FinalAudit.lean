import Parity.Certificate
open ECParity.Euler

example : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
    (-1 : ℂ) ^ Module.finrank ℤ E.toAffine.Point = rootNumber E := @parity
example : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃! w : ℂ, IsSign E w := @rootNumber_unique
example : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] {w : ℂ}, IsSign E w →
    (-1 : ℂ) ^ Module.finrank ℤ E.toAffine.Point = w := @parity_for_every_sign
#check @ECParity.Euler.parity
#check @ECParity.Euler.parity_for_every_sign
#check @ECParity.Euler.parity_certificate
#print ECParity.Euler.IsSign
#print ECParity.Euler.rootNumber
#print OAI.NumberTheory.BSD.MainStatement
#print OAI.NumberTheory.EllipticRank.pointRank
#print axioms OAI.NumberTheory.BSD.RADCOM.main
#print axioms ECParity.Euler.completions
#print axioms ECParity.Euler.rootNumber_spec
#print axioms ECParity.Euler.rootNumber_unique
#print axioms ECParity.Euler.scale_and_sign
#print axioms ECParity.Euler.order_and_rootNumber
#print axioms ECParity.Euler.sign_eq
#print axioms ECParity.Euler.parity
#print axioms ECParity.Euler.parity_for_every_sign
#print axioms ECParity.Euler.parity_certificate
