import PrimeLead
import PrimeMirror
import PrimeLevel
import PrimeFricke

/-! Recover a prime-level Fricke eigenform from arithmetic data.
No rank or analytic-order statement is used here. -/
namespace ECParity.Prime
open OAI.NumberTheory.RankCircuits
open XL.Classic CongruenceSubgroup UpperHalfPlane Polynomial
open OAI.NumberTheory.Transcendence.MixedTate.Modular (fricke)
open scoped XL XL.Assembly

/-- The level is the actual exceptional prime.  All coefficients and the
Fricke sign belong to the same atlas and the same normalized cusp form. -/
theorem primeForm (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (a : ℤ)
    (good : ∀ q : Nat.Primes, q ≠ p →
      ((E.baseChange (Padic q.val)).minimal (PadicInt q.val)).HasGoodReduction (PadicInt q.val))
    (hp : (E.baseChange (Padic p.val)).localPolynomial (PadicInt p.val) = 1 - C a * X)
    (ha : a ≠ 0) :
    ∃ (A : Atlas) (F : CuspForm (Gamma0 p.val) 2),
      (∀ q : Nat.Primes, (E.baseChange (Padic q.val)).localPolynomial (PadicInt q.val) = A.poly q) ∧
      A.trace p = a ∧ Score F A.tune ∧ fricke p.val F = -(a : ℂ) • (F : ℍ → ℂ) := by
  obtain ⟨A, poly, per, N, hn, f, hs, hf, ne⟩ := matchedLead E
  have eq := primeLevel_eq E p A N a poly hs good hp ha
  subst N
  let : NeZero p.val := hn
  obtain ⟨ht, h1, h0⟩ := primeLevel E p A p.val a poly hs good hp ha
  obtain ⟨F, score, he⟩ := prime_fricke (p := p) hf ne per h1 (fun h ↦ mirrorAt h h1 h0)
  exact ⟨A, F, poly, ht, score, ht ▸ he⟩

end ECParity.Prime
