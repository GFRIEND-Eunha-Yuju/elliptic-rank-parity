import PrimeForm
import PrimeCadence
import PrimeInputs
import CompletionPack

/-! Prime-level completions and signs.  There is no arithmetic rank input.
The equality of the scale to the sole exceptional prime is proved here,
not deduced from the mere existence of a completion. -/
namespace ECParity.Prime
open OAI.NumberTheory.RankCircuits Polynomial ECParity.Euler
open scoped XL

/-- A nonzero linear factor at p, good reduction elsewhere. -/
theorem primeCompletion (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (a : ℤ)
    (good : ∀ q : Nat.Primes, q ≠ p →
      ((E.baseChange (Padic q.val)).minimal (PadicInt q.val)).HasGoodReduction (PadicInt q.val))
    (hp : (E.baseChange (Padic p.val)).localPolynomial (PadicInt p.val) = 1 - C a * X)
    (ha : a ≠ 0) :
    ∃ L Λ : ℂ → ℂ, IsCompletedTuple E (L, Λ, p.val, (a : ℂ)) := by
  obtain ⟨A, F, poly, ht, hs, he⟩ := primeForm E p a good hp ha
  subst a
  let : NeZero p.val := ⟨p.property.ne_zero⟩
  exact completionOfScore (p := p) E poly hs ha he

/-- Uniqueness also pins down the sign and the scale of *every* completion. -/
theorem identifyCompletion {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : ℕ} {a : ℂ}
    (h : ∃ L Λ : ℂ → ℂ, IsCompletedTuple E (L, Λ, p, a)) :
    rootNumber E = a ∧ ∀ d, IsCompletedTuple E d → d.2.2 = (p, a) := by
  obtain ⟨L, Λ, h⟩ := h
  refine ⟨sign_eq_of_isSign (rootNumber_spec E) ⟨L, Λ, p, h⟩, ?_⟩
  intro d hd
  exact congrArg (fun d ↦ d.2.2) ((unique_completed_data E).unique hd h)

/-- No tables of root numbers or ranks are used in either computation. -/
theorem completion11 : ∃ L Λ : ℂ → ℂ, IsCompletedTuple (E11 ℚ) (L, Λ, 11, 1) := by
  let : (E11 ℚ).IsElliptic := E11_elliptic
  have h := primeCompletion (E11 ℚ) ⟨11, by decide⟩ 1 inputs11.1 inputs11.2 one_ne_zero
  simpa only [Int.cast_one] using h

theorem completion37 : ∃ L Λ : ℂ → ℂ, IsCompletedTuple (E37 ℚ) (L, Λ, 37, -1) := by
  let : (E37 ℚ).IsElliptic := E37_elliptic
  have h := primeCompletion (E37 ℚ) ⟨37, by decide⟩ (-1) inputs37.1 inputs37.2 (by decide)
  simpa only [Int.cast_neg, Int.cast_one] using h

theorem sign11 : @rootNumber (E11 ℚ) E11_elliptic = 1 :=
  (@identifyCompletion (E11 ℚ) E11_elliptic _ _ completion11).1

theorem sign37 : @rootNumber (E37 ℚ) E37_elliptic = -1 :=
  (@identifyCompletion (E37 ℚ) E37_elliptic _ _ completion37).1

theorem scaleSign11 (d) (hd : IsCompletedTuple (E11 ℚ) d) : d.2.2 = (11, 1) := by
  let : (E11 ℚ).IsElliptic := E11_elliptic
  exact (identifyCompletion completion11).2 d hd

theorem scaleSign37 (d) (hd : IsCompletedTuple (E37 ℚ) d) : d.2.2 = (37, -1) := by
  let : (E37 ℚ).IsElliptic := E37_elliptic
  exact (identifyCompletion completion37).2 d hd

end ECParity.Prime
