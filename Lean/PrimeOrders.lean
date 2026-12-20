import PrimeSigns

/-! Direct consequences for the central orders, before any application of BSD. -/
namespace ECParity.Prime
open OAI.NumberTheory.RankCircuits ECParity.Euler

/-- The entire representative has even finite order. -/
theorem order11 {L : ℂ → ℂ} (h : HW.IsLFunction (E11 ℚ) L) :
    ∃ n : ℕ, analyticOrderAt L 1 = n ∧ Even n := by
  obtain ⟨n, hn, hw⟩ := analytic_parity h
  have hp : (-1 : ℂ) ^ n = (-1 : ℂ) ^ 0 := by
    rw [pow_zero]
    exact (hw _ (@rootNumber_spec (E11 ℚ) E11_elliptic)).trans sign11
  exact ⟨n, hn, Nat.even_iff.mpr (pow_neg_one_iff.mp hp)⟩

/-- The entire representative has odd finite order. -/
theorem order37 {L : ℂ → ℂ} (h : HW.IsLFunction (E37 ℚ) L) :
    ∃ n : ℕ, analyticOrderAt L 1 = n ∧ Odd n := by
  obtain ⟨n, hn, hw⟩ := analytic_parity h
  have hp : (-1 : ℂ) ^ n = (-1 : ℂ) ^ 1 := by
    rw [pow_one]
    exact (hw _ (@rootNumber_spec (E37 ℚ) E37_elliptic)).trans sign37
  exact ⟨n, hn, Nat.odd_iff.mpr (pow_neg_one_iff.mp hp)⟩

/-- The negative sign forces central vanishing, without a rank computation. -/
theorem centralZero37 {L : ℂ → ℂ} (h : HW.IsLFunction (E37 ℚ) L) : L 1 = 0 := by
  by_contra hne
  have hzero : analyticOrderAt L 1 = 0 := analyticOrderAt_eq_zero.mpr (.inr hne)
  obtain ⟨n, hn, hodd⟩ := order37 h
  have hn0 : n = 0 := by exact_mod_cast hn.symm.trans hzero
  simp [hn0] at hodd

end ECParity.Prime
