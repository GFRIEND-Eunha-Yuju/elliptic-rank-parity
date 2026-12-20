import Parity.Completion
import Parity.Reflection

/-! # Uniqueness of the scale in the completed functional equation

The argument compares two completions of the same function. It does not identify the
scale with an arithmetic conductor.
-/

open Filter
open scoped Topology

namespace ECParity

/-- A nonvanishing punctured germ gives a test point to the right of the center. -/
private theorem exists_right_nonzero {F : ℂ → ℂ} (hne : ∀ᶠ s in 𝓝[≠] (1 : ℂ), F s ≠ 0) :
    ∃ s : ℂ, 1 < s.re ∧ s.re < 2 ∧ F s ≠ 0 := by
  have hgt : ∀ᶠ x in 𝓝[>] (1 : ℝ), 1 < x := self_mem_nhdsWithin
  have hlt : ∀ᶠ x in 𝓝[>] (1 : ℝ), x < 2 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (1 : ℝ) < 2 by norm_num))
  have ht : Tendsto Complex.ofReal (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · apply tendsto_nhdsWithin_of_tendsto_nhds
      simpa only [Complex.ofReal_one] using Complex.continuous_ofReal.tendsto (1 : ℝ)
    · filter_upwards [hgt] with x hx
      change (x : ℂ) ≠ 1
      simpa only [Complex.ofReal_one] using Complex.ofReal_injective.ne hx.ne'
  obtain ⟨x, hx, h₂, hF⟩ := (hgt.and (hlt.and (ht.eventually hne))).exists
  exact ⟨x, hx, h₂, hF⟩

/-- A common reflection scalar determines the positive scale uniquely for a fixed `L`
of finite nonnegative order at `1`. No nonvanishing assumption on the scalar is needed. -/
theorem unique_completion_scale {L : ℂ → ℂ} {N M n : ℕ} {w : ℂ}
    (hN : 0 < N) (hM : 0 < M) (hL : MeromorphicAt L 1)
    (ho : meromorphicOrderAt L 1 = (n : ℤ))
    (hfeN : ∀ s : ℂ, 0 < s.re → s.re < 2 → completed N L s = w * completed N L (2 - s))
    (hfeM : ∀ s : ℂ, 0 < s.re → s.re < 2 → completed M L s = w * completed M L (2 - s)) :
    N = M := by
  have hfin : meromorphicOrderAt (completed N L) 1 ≠ ⊤ := by
    rw [completed_order hN hL, ho]
    exact WithTop.coe_ne_top
  obtain ⟨s, hs, hs₂, hne⟩ := exists_right_nonzero
    ((meromorphicOrderAt_ne_top_iff_eventually_ne_zero (completed_meromorphicAt hN hL)).mp hfin)
  have hs₀ : 0 < s.re := zero_lt_one.trans hs
  -- Cross-multiplication avoids dividing by the gamma factors, `L`, or `w`.
  have cross (z : ℂ) : (N : ℂ) ^ (z / 2) * completed M L z =
      (M : ℂ) ^ (z / 2) * completed N L z := by
    unfold completed gammaFactor
    ring
  have href : (N : ℂ) ^ ((2 - s) / 2) * completed M L s =
      (M : ℂ) ^ ((2 - s) / 2) * completed N L s := by
    rw [hfeM s hs₀ hs₂, hfeN s hs₀ hs₂, mul_left_comm, cross (2 - s), mul_left_comm]
  have hp : (N : ℂ) ^ (s - 1) = (M : ℂ) ^ (s - 1) := by
    have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hm : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    rw [show s - 1 = s / 2 - (2 - s) / 2 by ring, Complex.cpow_sub _ _ hn,
      Complex.cpow_sub _ _ hm]
    apply (div_eq_div_iff (Complex.cpow_ne_zero_iff.mpr (.inl hn))
      (Complex.cpow_ne_zero_iff.mpr (.inl hm))).mpr
    apply mul_right_cancel₀ hne
    rw [mul_assoc, ← href, mul_left_comm, cross s, mul_left_comm, ← mul_assoc]
  have he := congrArg norm hp
  rw [Complex.norm_natCast_cpow_of_pos hN, Complex.norm_natCast_cpow_of_pos hM,
    Complex.sub_re, Complex.one_re] at he
  exact Nat.cast_injective (R := ℝ) ((Real.rpow_left_inj (Nat.cast_nonneg N) (Nat.cast_nonneg M)
    (sub_ne_zero.mpr hs.ne')).mp he)

/-- The reflection scalar of a completion is fixed by the order of `L` at `1`. -/
private theorem completion_sign {L : ℂ → ℂ} {N n : ℕ} {w : ℂ}
    (hN : 0 < N) (hL : MeromorphicAt L 1) (ho : meromorphicOrderAt L 1 = (n : ℤ))
    (hfe : ∀ s : ℂ, 0 < s.re → s.re < 2 → completed N L s = w * completed N L (2 - s)) :
    (-1 : ℂ) ^ n = w := by
  apply sign_of_reflection (completed_meromorphicAt hN hL) ((completed_order hN hL).trans ho)
  have hlo : ∀ᶠ s : ℂ in 𝓝 1, 0 < s.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
  have hhi : ∀ᶠ s : ℂ in 𝓝 1, s.re < 2 :=
    (isOpen_lt Complex.continuous_re continuous_const).mem_nhds (by simp)
  filter_upwards [hlo.filter_mono nhdsWithin_le_nhds, hhi.filter_mono nhdsWithin_le_nhds]
    with s hs ht using hfe s hs ht

/-- Even if both scalars are initially unknown, the two scales and the two scalars agree. -/
theorem unique_completion_scale_and_sign {L : ℂ → ℂ} {N M n : ℕ} {w v : ℂ}
    (hN : 0 < N) (hM : 0 < M) (hL : MeromorphicAt L 1)
    (ho : meromorphicOrderAt L 1 = (n : ℤ))
    (hfeN : ∀ s : ℂ, 0 < s.re → s.re < 2 → completed N L s = w * completed N L (2 - s))
    (hfeM : ∀ s : ℂ, 0 < s.re → s.re < 2 → completed M L s = v * completed M L (2 - s)) :
    N = M ∧ w = v := by
  have hwv := (completion_sign hN hL ho hfeN).symm.trans (completion_sign hM hL ho hfeM)
  subst v
  exact ⟨unique_completion_scale hN hM hL ho hfeN hfeM, rfl⟩

end ECParity
