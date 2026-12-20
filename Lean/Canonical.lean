import Parity.Analytic
import Mathlib.Algebra.Ring.Commute
import Mathlib.LinearAlgebra.Dimension.Finrank

/-! A choice-free formulation of the entire completion and a precise mod-two reduction.
This file does not import a statement or a proof of the rank conjecture. -/
open OAI.NumberTheory.RankCircuits
namespace ECParity.Euler

/-- Once the Euler product and functional equation are fixed, even the entire
completion, not just its sign, is unique. The positive integer is a scale,
not a definition of the arithmetic conductor. -/
theorem unique_completed_data (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃! d : (ℂ → ℂ) × (ℂ → ℂ) × ℕ × ℂ,
      HW.IsLFunction E d.1 ∧ Differentiable ℂ d.2.1 ∧ 0 < d.2.2.1 ∧
      (∀ s : ℂ, 0 < s.re → d.2.1 s = completed d.2.2.1 d.1 s) ∧
      ∀ s : ℂ, d.2.1 (2 - s) = d.2.2.2 * d.2.1 s := by
  obtain ⟨L, Λ, N, hL, hΛ, hN, hc, hf⟩ := rootNumber_spec E
  refine ⟨(L, Λ, N, rootNumber E), ⟨hL, hΛ, hN, hc, hf⟩, ?_⟩
  rintro ⟨G, Ξ, M, v⟩ ⟨hG, _, hM, hd, hg⟩
  obtain ⟨hscale, hsign⟩ := scale_and_sign hG hL hM hN hd hc hg hf
  have hfun : G = L := euler_unique hG hL
  change M = N at hscale
  change v = rootNumber E at hsign
  subst G M v
  have right : ∀ s : ℂ, 0 < s.re → Ξ s = Λ s :=
    fun s hs ↦ (hd s hs).trans (hc s hs).symm
  have same : Ξ = Λ := by
    funext s
    by_cases hs : 0 < s.re
    · exact right s hs
    · have ht : 0 < (2 - s).re := by
        simp only [Complex.sub_re, Complex.re_ofNat]
        exact sub_pos.mpr ((le_of_not_gt hs).trans_lt (by norm_num))
      have aux := congrArg (fun z : ℂ ↦ rootNumber E * z) (right (2 - s) ht)
      exact (sub_sub_cancel (2 : ℂ) s) ▸ ((hg (2 - s)).trans (aux.trans (hf (2 - s)).symm))
  subst Ξ
  rfl

/-- Two powers of minus one agree exactly when the exponents agree modulo two. -/
theorem pow_neg_one_iff {a b : ℕ} :
    ((-1 : ℂ) ^ a = (-1 : ℂ) ^ b) ↔ a % 2 = b % 2 := by
  rw [neg_one_pow_eq_pow_mod_two a, neg_one_pow_eq_pow_mod_two b]
  have ha := Nat.mod_two_eq_zero_or_one a
  have hb := Nat.mod_two_eq_zero_or_one b
  rcases ha with h | h <;> rcases hb with k | k <;> rw [h, k] <;> norm_num

/-- The residual arithmetic question is exactly congruence of the two finite
ranks, not necessarily equality. The natural witness binds the cardinal rank
before it is passed to `finrank`. -/
theorem rank_parity_iff_mod_two {E : WeierstrassCurve ℚ} [E.IsElliptic]
    {L : ℂ → ℂ} {r n : ℕ} (hL : HW.IsLFunction E L)
    (hr : Module.rank ℤ E.toAffine.Point = (r : Cardinal)) (hn : analyticOrderAt L 1 = n) :
    ((-1 : ℂ) ^ Module.finrank ℤ E.toAffine.Point = rootNumber E) ↔ r % 2 = n % 2 := by
  rw [Module.finrank_eq_of_rank_eq hr, ← analytic_sign hL hn (rootNumber_spec E)]
  exact pow_neg_one_iff

end ECParity.Euler
