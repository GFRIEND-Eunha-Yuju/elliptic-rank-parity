import Parity.Analytic
import OAI.NumberTheory.RankCircuits.XL.Classic.Cadence
import OAI.NumberTheory.RankCircuits.XL.North.Prime

/-! # From a signed Fricke eigenform to the Euler sign

The Mellin transform uses the ray `i x / sqrt N`. The weight-two Fricke
multiplier is the negative of the reflection coefficient. Keep the level and
both functions visible until the last step; a trace index alone is not a level.
-/

open OAI.NumberTheory.RankCircuits
open XL.Classic CongruenceSubgroup UpperHalfPlane
open OAI.NumberTheory.Transcendence.MixedTate.Modular (fricke)
open scoped XL

namespace ECParity.Prime

section FixedLevel

variable (E : WeierstrassCurve ℚ) {A : Atlas} {N : ℕ} [NeZero N] {p : Nat.Primes}
    {F : CuspForm (Gamma0 N) 2}
    (poly : ∀ q : Nat.Primes,
      (E.baseChange (Padic q.val)).localPolynomial (PadicInt q.val) = A.poly q)
    (hs : Score F A.tune) (nz : A.trace p ≠ 0)
    (he : fricke N F = -(A.trace p : ℂ) • (F : ℍ → ℂ))

include poly hs nz he

/-- The actual Mellin pair, with its full Euler product, scale and signed reflection. -/
theorem cadenceOfScore :
    HW.IsLFunction E (Cadence.plain F) ∧ Differentiable ℂ (Cadence.completed F) ∧
    0 < N ∧
    (∀ s : ℂ, 0 < s.re → Cadence.completed F s = ECParity.completed N (Cadence.plain F) s) ∧
    ∀ s : ℂ, Cadence.completed F (2 - s) = (A.trace p : ℂ) * Cadence.completed F s := by
  obtain ⟨hd, hfe⟩ := Cadence.fe (Int.cast_ne_zero.mpr nz) he
  refine ⟨⟨Cadence.plain_diff hd, ?_⟩, hd, NeZero.pos N, ?_, hfe⟩
  · intro s hσ
    rw [Cadence.plain_eq hs hσ]
    unfold HW.localFactor
    simp_rw [poly]
    exact A.euler hσ
  · intro s hσ
    unfold ECParity.completed ECParity.gammaFactor
    rw [← Cadence.scale_eq]
    exact Cadence.plain_complete hσ

/-- Existential witnesses for `IsSign`, without hiding the prescribed level `N`. -/
theorem completionOfScore :
    ∃ L Λ : ℂ → ℂ, HW.IsLFunction E L ∧ Differentiable ℂ Λ ∧ 0 < N ∧
      (∀ s : ℂ, 0 < s.re → Λ s = ECParity.completed N L s) ∧
      ∀ s : ℂ, Λ (2 - s) = (A.trace p : ℂ) * Λ s :=
  ⟨Cadence.plain F, Cadence.completed F, cadenceOfScore E poly hs nz he⟩

/-- Any other normalized reflection for the same Euler product has this scale and sign. -/
theorem scaleAndSignOfScore {G Ξ : ℂ → ℂ} {M : ℕ} {v : ℂ}
    (hG : HW.IsLFunction E G) (hM : 0 < M)
    (hc : ∀ s : ℂ, 0 < s.re → Ξ s = ECParity.completed M G s)
    (hf : ∀ s : ℂ, Ξ (2 - s) = v * Ξ s) : M = N ∧ v = (A.trace p : ℂ) := by
  obtain ⟨hL, _, hN, hcN, hfN⟩ := cadenceOfScore E poly hs nz he
  exact ECParity.Euler.scale_and_sign hG hL hM hN hc hcN hf hfN

/-- The same pair also meets the upstream specification, including the sign dichotomy.
The dichotomy follows from analytic parity, not from an extra trace assumption. -/
theorem isCompletionOfScore :
    HW.IsCompletion E (Cadence.plain F) (Cadence.completed F) := by
  obtain ⟨hL, hd, hN, hc, hf⟩ := cadenceOfScore E poly hs nz he
  have hw : ECParity.Euler.IsSign E (A.trace p : ℂ) :=
    ⟨Cadence.plain F, Cadence.completed F, N, hL, hd, hN, hc, hf⟩
  obtain ⟨n, _, hpar⟩ := ECParity.Euler.analytic_parity hL
  refine ⟨hL, hd, ⟨N, hN, hc⟩, (A.trace p : ℂ), ?_, hf⟩
  rw [← hpar _ hw]
  apply neg_one_pow_eq_or

end FixedLevel

/-- Forget only the level and the two witnesses, retaining the prescribed Euler sign. -/
theorem signOfScore (E : WeierstrassCurve ℚ) [E.IsElliptic]
    {A : Atlas} {N : ℕ} [NeZero N] {p : Nat.Primes} {F : CuspForm (Gamma0 N) 2}
    (poly : ∀ q : Nat.Primes,
      (E.baseChange (Padic q.val)).localPolynomial (PadicInt q.val) = A.poly q)
    (hs : Score F A.tune) (nz : A.trace p ≠ 0)
    (he : fricke N F = -(A.trace p : ℂ) • (F : ℍ → ℂ)) :
    ECParity.Euler.IsSign E (A.trace p : ℂ) := by
  obtain ⟨L, Λ, h⟩ := completionOfScore E poly hs nz he
  exact ⟨L, Λ, N, h⟩

/-- Compare the prescribed sign with the root number selected by modularity. -/
theorem rootNumberOfScore (E : WeierstrassCurve ℚ) [E.IsElliptic]
    {A : Atlas} {N : ℕ} [NeZero N] {p : Nat.Primes} {F : CuspForm (Gamma0 N) 2}
    (poly : ∀ q : Nat.Primes,
      (E.baseChange (Padic q.val)).localPolynomial (PadicInt q.val) = A.poly q)
    (hs : Score F A.tune) (nz : A.trace p ≠ 0)
    (he : fricke N F = -(A.trace p : ℂ) • (F : ℍ → ℂ)) :
    ECParity.Euler.rootNumber E = (A.trace p : ℂ) :=
  ECParity.Euler.sign_eq_of_isSign (ECParity.Euler.rootNumber_spec E)
    (signOfScore E poly hs nz he)

/-- At prime level, the scale of any competing completion is the prime itself.
The arithmetic identification of the form's level is separate from this comparison. -/
theorem primeScaleAndSignOfScore (E : WeierstrassCurve ℚ)
    {A : Atlas} {p : Nat.Primes} {F : CuspForm (Gamma0 p.val) 2}
    (poly : ∀ q : Nat.Primes,
      (E.baseChange (Padic q.val)).localPolynomial (PadicInt q.val) = A.poly q)
    (hs : Score F A.tune) (nz : A.trace p ≠ 0)
    (he : fricke p.val F = -(A.trace p : ℂ) • (F : ℍ → ℂ))
    {G Ξ : ℂ → ℂ} {M : ℕ} {v : ℂ}
    (hG : HW.IsLFunction E G) (hM : 0 < M)
    (hc : ∀ s : ℂ, 0 < s.re → Ξ s = ECParity.completed M G s)
    (hf : ∀ s : ℂ, Ξ (2 - s) = v * Ξ s) : M = p.val ∧ v = (A.trace p : ℂ) :=
  scaleAndSignOfScore E poly hs nz he hG hM hc hf

end ECParity.Prime
