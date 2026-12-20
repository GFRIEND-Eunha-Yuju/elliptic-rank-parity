import Parity.Modular
import Parity.EulerBridge
import OAI.NumberTheory.BSD.RADCOM

/-! The implementation theorem, not the Comparator challenge, supplies the rank identity. -/
open OAI.NumberTheory
namespace ECParity.Euler

theorem parity (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    (-1 : ℂ) ^ Module.finrank ℤ E.toAffine.Point = rootNumber E :=
  sign_eq BSD.RADCOM.main E (rootNumber_spec E)

/-- The statement does not depend on choosing a particular completion. -/
theorem parity_for_every_sign (E : WeierstrassCurve ℚ) [E.IsElliptic] {w : ℂ}
    (hw : IsSign E w) : (-1 : ℂ) ^ Module.finrank ℤ E.toAffine.Point = w :=
  sign_eq BSD.RADCOM.main E hw

end ECParity.Euler
