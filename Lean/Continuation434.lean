import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NormNum

/-! # Uniqueness of the punctured germ of a meromorphic continuation at one -/

open Filter
open scoped Topology

namespace ECParity

/-- Two meromorphic continuations from the right half-plane agree in a punctured
neighborhood of `1`. They need not agree at `1` itself. -/
theorem continuation_germ {L G : ℂ → ℂ} (hL : Meromorphic L) (hG : Meromorphic G)
    (h : ∀ s : ℂ, 3 / 2 < s.re → L s = G s) : L =ᶠ[𝓝[≠] (1 : ℂ)] G := by
  have hdiff : MeromorphicOn (L - G) Set.univ := fun z _ ↦ (hL z).sub (hG z)
  -- The half-plane contains an open neighborhood of `2`.
  have h₂ : meromorphicOrderAt (L - G) 2 = ⊤ := by
    have hlt : (3 : ℝ) / 2 < (2 : ℂ).re := by norm_num
    have ht : Tendsto Complex.re (𝓝[≠] (2 : ℂ)) (𝓝 (2 : ℂ).re) :=
      Complex.continuous_re.continuousWithinAt
    apply meromorphicOrderAt_eq_top_iff.mpr
    filter_upwards [ht.eventually (Ioi_mem_nhds hlt)] with s hs
    exact sub_eq_zero.mpr (h s hs)
  -- Propagate vanishing of the punctured germ, not equality of point values.
  have h₁ : meromorphicOrderAt (L - G) 1 = ⊤ :=
    hdiff.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ
      (Set.mem_univ 2) (Set.mem_univ 1) h₂
  filter_upwards [meromorphicOrderAt_eq_top_iff.mp h₁] with s hs
  exact sub_eq_zero.mp hs

/-- The order at `1` is independent of the choice of meromorphic continuation. -/
theorem continuation_order {L G : ℂ → ℂ} (hL : Meromorphic L) (hG : Meromorphic G)
    (h : ∀ s : ℂ, 3 / 2 < s.re → L s = G s) : meromorphicOrderAt L 1 = meromorphicOrderAt G 1 :=
  meromorphicOrderAt_congr (continuation_germ hL hG h)

end ECParity

/-! # The manuscript's Lemma `cont` and the order of an entire representative

The two original results above are reused verbatim. The following statements
compare a meromorphic representative `G` with an entire representative `L`.
The value assigned to `G` at the centre is not part of the punctured germ.
-/

namespace ECParity

variable {G L : ℂ → ℂ}

/-- Both conclusions of Lemma `cont`, without any regularity at the centre
beyond meromorphicity. In particular, the order may be infinite. -/
theorem continuation_germ_and_order (hG : Meromorphic G) (hL : Meromorphic L)
    (h : ∀ s : ℂ, 3 / 2 < s.re → G s = L s) :
    (G =ᶠ[𝓝[≠] (1 : ℂ)] L) ∧ meromorphicOrderAt G 1 = meromorphicOrderAt L 1 :=
  ⟨continuation_germ hG hL h, continuation_order hG hL h⟩

/-- Compare the two order types by the natural map from extended naturals to
extended integers. This takes infinity to infinity, not to zero. -/
theorem continuation_order_eq_analytic (hG : Meromorphic G) (hL : Differentiable ℂ L)
    (h : ∀ s : ℂ, 3 / 2 < s.re → G s = L s) :
    meromorphicOrderAt G 1 = (analyticOrderAt L 1).map (fun n : ℕ ↦ (n : ℤ)) := by
  have hm : Meromorphic L := fun z ↦ (hL.analyticAt z).meromorphicAt
  exact (continuation_order hG hm h).trans (hL.analyticAt 1).meromorphicOrderAt_eq

/-- A finite analytic order can be used directly as an integer-valued order.
The finiteness witness is an input, not an implicit conversion. -/
theorem continuation_order_of_analyticOrderAt (hG : Meromorphic G) (hL : Differentiable ℂ L)
    (h : ∀ s : ℂ, 3 / 2 < s.re → G s = L s) {n : ℕ} (hn : analyticOrderAt L 1 = n) :
    meromorphicOrderAt G 1 = (n : ℤ) := by
  rw [continuation_order_eq_analytic hG hL h, hn, ENat.map_natCast]

/-- The right-half-plane condition only. At every rational prime use the local
polynomial of the base change to the p-adic field. No bad primes are deleted. -/
def HasRationalEulerProduct (E : WeierstrassCurve ℚ) (F : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, 3 / 2 < s.re →
    HasProd (fun p : Nat.Primes ↦
      letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
      let D := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
      (D.eval₂ (Int.castRingHom ℂ) ((p.val : ℂ) ^ (-s)))⁻¹) (F s)

variable {E : WeierstrassCurve ℚ}

/-- `HasProd.unique` supplies agreement; no convergence or continuation
existence theorem is postulated inside the proof. -/
theorem same_euler_product_germ_and_order (hG : Meromorphic G) (hL : Meromorphic L)
    (pG : HasRationalEulerProduct E G) (pL : HasRationalEulerProduct E L) :
    (G =ᶠ[𝓝[≠] (1 : ℂ)] L) ∧ meromorphicOrderAt G 1 = meromorphicOrderAt L 1 :=
  continuation_germ_and_order hG hL (fun s hs ↦ (pG s hs).unique (pL s hs))

/-- The exact same all-prime product connects a meromorphic order to the
analytic order of the entire representative, including the finite witness case. -/
theorem same_euler_product_analytic (hG : Meromorphic G) (hL : Differentiable ℂ L)
    (pG : HasRationalEulerProduct E G) (pL : HasRationalEulerProduct E L) :
    (G =ᶠ[𝓝[≠] (1 : ℂ)] L) ∧
    meromorphicOrderAt G 1 = (analyticOrderAt L 1).map (fun n : ℕ ↦ (n : ℤ)) ∧
    ∀ n : ℕ, analyticOrderAt L 1 = n → meromorphicOrderAt G 1 = (n : ℤ) := by
  have h : ∀ s : ℂ, 3 / 2 < s.re → G s = L s :=
    fun s hs ↦ (pG s hs).unique (pL s hs)
  have hm : Meromorphic L := fun z ↦ (hL.analyticAt z).meromorphicAt
  exact ⟨continuation_germ hG hm h, continuation_order_eq_analytic hG hL h,
    fun _ hn ↦ continuation_order_of_analyticOrderAt hG hL h hn⟩

end ECParity

-- Keep the exact statements and kernel dependency reports in the build log.
#check @ECParity.continuation_germ
#check @ECParity.continuation_order
#check @ECParity.continuation_germ_and_order
#check @ECParity.continuation_order_eq_analytic
#check @ECParity.continuation_order_of_analyticOrderAt
#check @ECParity.same_euler_product_germ_and_order
#check @ECParity.same_euler_product_analytic
#print axioms ECParity.continuation_germ
#print axioms ECParity.continuation_order
#print axioms ECParity.continuation_germ_and_order
#print axioms ECParity.continuation_order_eq_analytic
#print axioms ECParity.continuation_order_of_analyticOrderAt
#print axioms ECParity.same_euler_product_germ_and_order
#print axioms ECParity.same_euler_product_analytic
