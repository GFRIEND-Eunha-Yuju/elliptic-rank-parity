import Parity.Certificate
import Canonical

/-! Recheck the endpoints with the local factors and the cardinal-valued rank
spelled out. This audit uses no term of type `BSD.MainStatement` as an input. -/
namespace ECParity.Inspection

/-- An independently written copy of the product condition, using the local
polynomial of mathlib over the p-adic integers, for every rational prime. -/
def EulerContinuation (E : WeierstrassCurve ℚ) (L : ℂ → ℂ) : Prop :=
  Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re →
    HasProd (fun p : Nat.Primes ↦
      letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
      let D := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
      (D.eval₂ (Int.castRingHom ℂ) ((p.val : ℂ) ^ (-s)))⁻¹) (L s)

example : ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
    (∃! L : ℂ → ℂ, EulerContinuation E L) ∧
      ∀ L : ℂ → ℂ, EulerContinuation E L →
        ∃ n : ℕ, analyticOrderAt L 1 = n ∧ Module.rank ℤ E.toAffine.Point = (n : Cardinal) :=
  @OAI.NumberTheory.BSD.RADCOM.main

example : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
    ∃ (L : ℂ → ℂ) (n : ℕ), EulerContinuation E L ∧ analyticOrderAt L 1 = n ∧
      Module.rank ℤ E.toAffine.Point = (n : Cardinal) ∧ (-1 : ℂ) ^ n = Euler.rootNumber E :=
  @ECParity.Euler.parity_certificate

/-- No chosen sign or implicit rank hypothesis appears on either side. -/
theorem literal_parity (E : WeierstrassCurve ℚ) [E.IsElliptic] (w : ℂ) :
    (∃ (L Λ : ℂ → ℂ) (N : ℕ), EulerContinuation E L ∧ Differentiable ℂ Λ ∧ 0 < N ∧
      (∀ s : ℂ, 0 < s.re → Λ s =
        (N : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * L s) ∧
      ∀ s : ℂ, Λ (2 - s) = w * Λ s) ↔ (-1 : ℂ) ^ Module.finrank ℤ E.toAffine.Point = w := by
  change Euler.IsSign E w ↔ _
  constructor
  · exact Euler.parity_for_every_sign E
  · intro hw
    rw [← hw, Euler.parity E]
    exact Euler.rootNumber_spec E

#check @ECParity.Inspection.literal_parity
#print axioms ECParity.Inspection.literal_parity
#print axioms OAI.NumberTheory.BSD.RADCOM.main
#print axioms ECParity.Euler.parity
#print axioms ECParity.Euler.parity_certificate
end ECParity.Inspection
