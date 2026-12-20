import Parity.Modular
import Parity.Rigidity
import Parity.Nonzero

/-! Analytic parity, independent of the arithmetic rank theorem. -/
open OAI.NumberTheory.RankCircuits
namespace ECParity.Euler

/-- No order hypothesis and no non-vanishing hypothesis. -/
theorem analytic_parity {E : WeierstrassCurve ℚ} {L : ℂ → ℂ} (hL : HW.IsLFunction E L) :
    ∃ n : ℕ, analyticOrderAt L 1 = n ∧ ∀ w : ℂ, IsSign E w → (-1 : ℂ) ^ n = w := by
  obtain ⟨n, hn⟩ := Nonzero.finite_order hL
  exact ⟨n, hn, fun _ hw ↦ analytic_sign hL hn hw⟩

theorem sign_eq_of_isSign {E : WeierstrassCurve ℚ} {w v : ℂ} (hw : IsSign E w)
    (hv : IsSign E v) : w = v := by
  have ⟨L, _, _, hL, _⟩ := hw
  obtain ⟨n, hn, he⟩ := analytic_parity hL
  exact (he w hw).symm.trans (he v hv)

theorem rootNumber_unique (E : WeierstrassCurve ℚ) [E.IsElliptic] : ∃! w, IsSign E w :=
  ⟨rootNumber E, rootNumber_spec E, fun _ hw ↦ sign_eq_of_isSign hw (rootNumber_spec E)⟩

/-- The order is finite, and its parity is the sign chosen by modularity. -/
theorem order_and_rootNumber (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ (L : ℂ → ℂ) (n : ℕ), HW.IsLFunction E L ∧ analyticOrderAt L 1 = n ∧
      (-1 : ℂ) ^ n = rootNumber E := by
  obtain ⟨L, _, _, hL, _⟩ := rootNumber_spec E
  obtain ⟨n, hn, he⟩ := analytic_parity hL
  exact ⟨L, n, hL, hn, he _ (rootNumber_spec E)⟩

/-- Neither sign nor scale depends on a choice of witnesses. -/
theorem scale_and_sign {E : WeierstrassCurve ℚ} {L G Λ Ξ : ℂ → ℂ} {N M : ℕ} {w v : ℂ}
    (hL : HW.IsLFunction E L) (hG : HW.IsLFunction E G) (hN : 0 < N) (hM : 0 < M)
    (hc : ∀ s : ℂ, 0 < s.re → Λ s = completed N L s)
    (hc' : ∀ s : ℂ, 0 < s.re → Ξ s = completed M G s)
    (hf : ∀ s : ℂ, Λ (2 - s) = w * Λ s) (hf' : ∀ s : ℂ, Ξ (2 - s) = v * Ξ s) :
    N = M ∧ w = v := by
  obtain ⟨_, hn⟩ := Nonzero.finite_order hL
  exact euler_rigidity hL hG hn hN hM hc hc' hf hf'

end ECParity.Euler
