import Parity.Sign
import Parity.Scale

/-! Uniqueness of the actual Euler continuation, scale and reflection scalar, without
any rank input. The order is assumed finite only in the last two results. -/
open OAI.NumberTheory.RankCircuits Filter
open scoped Topology
namespace ECParity.Euler

/-- Compare the Euler products first, then invoke analytic continuation. -/
theorem euler_unique {E : WeierstrassCurve ℚ} {L G : ℂ → ℂ}
    (hL : HW.IsLFunction E L) (hG : HW.IsLFunction E G) : L = G := by
  have hd : ∀ᶠ z : ℂ in 𝓝 2, 3 / 2 < z.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  have ha : AnalyticOnNhd ℂ L Set.univ := fun z _ ↦ hL.1.analyticAt z
  have hb : AnalyticOnNhd ℂ G Set.univ := fun z _ ↦ hG.1.analyticAt z
  exact ha.eq_of_eventuallyEq hb (hd.mono fun z hz ↦ (hL.2 z hz).unique (hG.2 z hz))

/-- The pointwise formula on the strip, oriented for the reflection lemma. -/
theorem on_strip {Λ L : ℂ → ℂ} {N : ℕ} {w : ℂ}
    (hc : ∀ z : ℂ, 0 < z.re → Λ z = completed N L z)
    (hf : ∀ z : ℂ, Λ (2 - z) = w * Λ z) :
    ∀ s : ℂ, 0 < s.re → s.re < 2 → completed N L s = w * completed N L (2 - s) := by
  intro s hs ht
  have hs' : 0 < (2 - s).re := by simpa using sub_pos.mpr ht
  have h := hf (2 - s)
  rw [sub_sub_cancel, hc s hs, hc (2 - s) hs'] at h
  exact h

/-- Analytic parity, for any entire continuation of the true Euler product. -/
theorem analytic_sign {E : WeierstrassCurve ℚ} {L : ℂ → ℂ} {n : ℕ} {w : ℂ}
    (hL : HW.IsLFunction E L) (ho : analyticOrderAt L 1 = n) (hw : IsSign E w) :
    (-1 : ℂ) ^ n = w := by
  obtain ⟨G, Λ, N, hG, _, hN, hc, hf⟩ := hw
  have h := euler_unique hL hG
  subst G
  have hm := (hL.1.analyticAt 1).meromorphicAt
  have horder : meromorphicOrderAt L 1 = (n : ℤ) := by
    rw [(hL.1.analyticAt 1).meromorphicOrderAt_eq, ho, ENat.map_natCast]
  apply sign_of_reflection (completed_meromorphicAt hN hm) ((completed_order hN hm).trans horder)
  have hlo : ∀ᶠ s : ℂ in 𝓝 1, 0 < s.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
  have hhi : ∀ᶠ s : ℂ in 𝓝 1, s.re < 2 :=
    (isOpen_lt Complex.continuous_re continuous_const).mem_nhds (by simp)
  filter_upwards [hlo.filter_mono nhdsWithin_le_nhds, hhi.filter_mono nhdsWithin_le_nhds]
    with s hs ht using on_strip hc hf s hs ht

/-- The scale is unique even when the witnesses for the two Euler products differ. -/
theorem euler_rigidity {E : WeierstrassCurve ℚ} {L G Λ Ξ : ℂ → ℂ} {N M n : ℕ} {w v : ℂ}
    (hL : HW.IsLFunction E L) (hG : HW.IsLFunction E G) (ho : analyticOrderAt L 1 = n)
    (hN : 0 < N) (hM : 0 < M)
    (hc : ∀ s : ℂ, 0 < s.re → Λ s = completed N L s)
    (hc' : ∀ s : ℂ, 0 < s.re → Ξ s = completed M G s)
    (hf : ∀ s : ℂ, Λ (2 - s) = w * Λ s) (hf' : ∀ s : ℂ, Ξ (2 - s) = v * Ξ s) :
    N = M ∧ w = v := by
  have h := euler_unique hL hG
  subst G
  have horder : meromorphicOrderAt L 1 = (n : ℤ) := by
    rw [(hL.1.analyticAt 1).meromorphicOrderAt_eq, ho, ENat.map_natCast]
  exact unique_completion_scale_and_sign hN hM (hL.1.analyticAt 1).meromorphicAt horder
    (on_strip hc hf) (on_strip hc' hf')

end ECParity.Euler
