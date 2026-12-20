import PrimeCadence
open OAI.NumberTheory.RankCircuits
open XL.Classic CongruenceSubgroup UpperHalfPlane
open OAI.NumberTheory.Transcendence.MixedTate.Modular (fricke)
open scoped XL

-- Contract 1: the requested interface, including explicit/implicit argument order.
example : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] {A : Atlas} {N : ℕ} [NeZero N]
    {p : Nat.Primes} {F : CuspForm (Gamma0 N) 2},
    (∀ q : Nat.Primes,
      (E.baseChange (Padic q.val)).localPolynomial (PadicInt q.val) = A.poly q) →
    Score F A.tune → A.trace p ≠ 0 →
    fricke N F = -(A.trace p : ℂ) • (F : ℍ → ℂ) →
    ECParity.Euler.IsSign E (A.trace p : ℂ) := @ECParity.Prime.signOfScore

-- Contract 2: the two witnesses at the given N, with no extra assumptions.
example : ∀ (E : WeierstrassCurve ℚ) {A : Atlas} {N : ℕ} [NeZero N]
    {p : Nat.Primes} {F : CuspForm (Gamma0 N) 2},
    (∀ q : Nat.Primes,
      (E.baseChange (Padic q.val)).localPolynomial (PadicInt q.val) = A.poly q) →
    Score F A.tune → A.trace p ≠ 0 →
    fricke N F = -(A.trace p : ℂ) • (F : ℍ → ℂ) →
    ∃ L Λ : ℂ → ℂ, HW.IsLFunction E L ∧ Differentiable ℂ Λ ∧ 0 < N ∧
      (∀ s : ℂ, 0 < s.re → Λ s = ECParity.completed N L s) ∧
      ∀ s : ℂ, Λ (2 - s) = (A.trace p : ℂ) * Λ s := @ECParity.Prime.completionOfScore

-- Contract 3: an independent level calculation suffices to identify a competing scale.
example (E : WeierstrassCurve ℚ) {A : Atlas} {N : ℕ} [NeZero N]
    {p : Nat.Primes} {F : CuspForm (Gamma0 N) 2}
    (poly : ∀ q : Nat.Primes,
      (E.baseChange (Padic q.val)).localPolynomial (PadicInt q.val) = A.poly q)
    (hs : Score F A.tune) (nz : A.trace p ≠ 0)
    (he : fricke N F = -(A.trace p : ℂ) • (F : ℍ → ℂ))
    (hp : N = p.val) {G Ξ : ℂ → ℂ} {M : ℕ} {v : ℂ}
    (hG : HW.IsLFunction E G) (hM : 0 < M)
    (hc : ∀ s : ℂ, 0 < s.re → Ξ s = ECParity.completed M G s)
    (hf : ∀ s : ℂ, Ξ (2 - s) = v * Ξ s) : M = p.val ∧ v = (A.trace p : ℂ) := by
  obtain ⟨hMN, hv⟩ := ECParity.Prime.scaleAndSignOfScore E poly hs nz he hG hM hc hf
  exact ⟨hMN.trans hp, hv⟩
#check @ECParity.Prime.cadenceOfScore
#print axioms ECParity.Prime.cadenceOfScore
#check @ECParity.Prime.completionOfScore
#print axioms ECParity.Prime.completionOfScore
#check @ECParity.Prime.scaleAndSignOfScore
#print axioms ECParity.Prime.scaleAndSignOfScore
#check @ECParity.Prime.isCompletionOfScore
#print axioms ECParity.Prime.isCompletionOfScore
#check @ECParity.Prime.signOfScore
#print axioms ECParity.Prime.signOfScore
#check @ECParity.Prime.rootNumberOfScore
#print axioms ECParity.Prime.rootNumberOfScore
#check @ECParity.Prime.primeScaleAndSignOfScore
#print axioms ECParity.Prime.primeScaleAndSignOfScore
#print axioms OAI.NumberTheory.RankCircuits.XL.Classic.Cadence.fe
#print axioms OAI.NumberTheory.RankCircuits.XL.Classic.Cadence.plain_diff
#print axioms OAI.NumberTheory.RankCircuits.XL.Classic.Cadence.plain_eq
#print axioms OAI.NumberTheory.RankCircuits.XL.Classic.Cadence.plain_complete
#print axioms OAI.NumberTheory.RankCircuits.XL.Classic.Cadence.scale_eq
#print axioms OAI.NumberTheory.RankCircuits.XL.Classic.Atlas.euler
#print axioms ECParity.Euler.scale_and_sign
#print axioms ECParity.Euler.analytic_parity
#print axioms ECParity.Euler.sign_eq_of_isSign
#print axioms ECParity.Euler.rootNumber_spec
