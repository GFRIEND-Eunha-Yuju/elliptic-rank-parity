import Parity.Full
import Parity.Analytic

/-! A natural-number witness connecting cardinal rank, central order and sign.
No conversion of an infinite order or an infinite rank to zero is used. -/
open OAI.NumberTheory OAI.NumberTheory.RankCircuits
namespace ECParity.Euler

theorem parity_certificate (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ (L : ℂ → ℂ) (n : ℕ), HW.IsLFunction E L ∧ analyticOrderAt L 1 = n ∧
      Module.rank ℤ E.toAffine.Point = (n : Cardinal) ∧ (-1 : ℂ) ^ n = rootNumber E := by
  obtain ⟨L, _, _, hL, _⟩ := rootNumber_spec E
  have he : EllipticRank.IsLFunction E L := hL
  obtain ⟨n, ho, hr⟩ := (BSD.RADCOM.main E inferInstance).2 L he
  exact ⟨L, n, hL, ho, hr, analytic_sign hL ho (rootNumber_spec E)⟩

end ECParity.Euler
