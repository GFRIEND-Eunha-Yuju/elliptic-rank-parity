import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-! # The sign of a local reflection at one -/

open Filter
open scoped Topology

namespace ECParity

/-- Reflection around `1` acts on a meromorphic germ of finite order `n` by the sign
`(-1)^n` whenever it acts by a constant scalar. No value of `F` at `1` is required. -/
theorem sign_of_reflection {F : ℂ → ℂ} {w : ℂ} {n : ℕ}
    (hm : MeromorphicAt F 1) (ho : meromorphicOrderAt F 1 = (n : ℤ))
    (hfe : ∀ᶠ s in 𝓝[≠] (1 : ℂ), F s = w * F (2 - s)) : (-1 : ℂ) ^ n = w := by
  obtain ⟨g, hg, hg₁, hfac⟩ := (meromorphicOrderAt_eq_int_iff hm).mp ho
  simp only [zpow_natCast, smul_eq_mul] at hfac
  have hfix : (2 : ℂ) - 1 = 1 := by ring
  have hr : Tendsto (fun s : ℂ ↦ 2 - s) (𝓝[≠] 1) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun s : ℂ ↦ 2 - s) 1 := continuousAt_const.sub continuousAt_id
      apply tendsto_nhdsWithin_of_tendsto_nhds
      simpa only [hfix] using hc.tendsto
    · filter_upwards [self_mem_nhdsWithin] with s hs
      change s ≠ 1 at hs
      change 2 - s ≠ 1
      intro he
      exact hs (by calc
        s = 2 - (2 - s) := (sub_sub_cancel _ _).symm
        _ = 1 := by rw [he, hfix])
  -- Evaluate the functional equation at the reflected point and cancel the common power.
  have hcompare : ∀ᶠ s in 𝓝[≠] (1 : ℂ), (-1 : ℂ) ^ n * g (2 - s) = w * g s := by
    filter_upwards [self_mem_nhdsWithin, hfac, hr.eventually hfac, hr.eventually hfe]
      with s hs hsF hrF he
    change s ≠ 1 at hs
    rw [sub_sub_cancel, hrF, hsF] at he
    apply mul_left_cancel₀ (pow_ne_zero n (sub_ne_zero.mpr hs))
    calc
      (s - 1) ^ n * ((-1 : ℂ) ^ n * g (2 - s)) = (2 - s - 1) ^ n * g (2 - s) := by
        rw [← mul_assoc, ← mul_pow, show (s - 1) * (-1) = 2 - s - 1 by ring]
      _ = w * ((s - 1) ^ n * g s) := he
      _ = (s - 1) ^ n * (w * g s) := mul_left_comm _ _ _
  -- The analytic factor has the same nonzero limit on both sides of the reflection.
  have ht : Tendsto g (𝓝[≠] 1) (𝓝 (g 1)) := hg.continuousAt.continuousWithinAt
  apply mul_right_cancel₀ hg₁
  exact tendsto_nhds_unique_of_eventuallyEq ((ht.comp hr).const_mul _) (ht.const_mul w) hcompare

end ECParity
