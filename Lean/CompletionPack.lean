import Canonical

open OAI.NumberTheory.RankCircuits
namespace ECParity.Euler

/-- No arithmetic condition restricts which completions count for uniqueness. -/
abbrev IsCompletedTuple (E : WeierstrassCurve ℚ)
    (d : (ℂ → ℂ) × (ℂ → ℂ) × ℕ × ℂ) : Prop :=
  HW.IsLFunction E d.1 ∧ Differentiable ℂ d.2.1 ∧ 0 < d.2.2.1 ∧
  (∀ s : ℂ, 0 < s.re → d.2.1 s = completed d.2.2.1 d.1 s) ∧
  ∀ s : ℂ, d.2.1 (2 - s) = d.2.2.2 * d.2.1 s

abbrev CompletedRankParity (E : WeierstrassCurve ℚ) [E.IsElliptic] : Prop :=
  (∃! d, IsCompletedTuple E d) ∧ ∀ d, IsCompletedTuple E d → ∃! n : ℕ,
    Module.rank ℤ E.toAffine.Point = (n : Cardinal) ∧ analyticOrderAt d.1 1 = n ∧
    Module.finrank ℤ E.toAffine.Point = n ∧ d.2.2.2 = rootNumber E ∧
    d.2.2.2 = (-1 : ℂ) ^ n ∧ d.2.2.2 = (-1 : ℂ) ^ Module.finrank ℤ E.toAffine.Point

theorem unique_completed_parity_of_rank (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hRank : ∃ (L : ℂ → ℂ) (n : ℕ), HW.IsLFunction E L ∧ analyticOrderAt L 1 = n ∧
      Module.rank ℤ E.toAffine.Point = (n : Cardinal)) : CompletedRankParity E := by
  refine ⟨unique_completed_data E, ?_⟩
  intro d hd
  obtain ⟨L, n, hL, ho, hr⟩ := hRank
  rw [euler_unique hL hd.1] at ho
  have hf : Module.finrank ℤ E.toAffine.Point = n := Module.finrank_eq_of_rank_eq hr
  have hw : d.2.2.2 = rootNumber E :=
    sign_eq_of_isSign (E := E) ⟨d.1, d.2.1, d.2.2.1, hd⟩ (rootNumber_spec E)
  have hn : d.2.2.2 = (-1 : ℂ) ^ n :=
    (analytic_sign hd.1 ho (show IsSign E d.2.2.2 from ⟨d.1, d.2.1, d.2.2.1, hd⟩)).symm
  have hp : d.2.2.2 = (-1 : ℂ) ^ Module.finrank ℤ E.toAffine.Point := by rw [hf]; exact hn
  refine ⟨n, ⟨hr, ho, hf, hw, hn, hp⟩, ?_⟩
  rintro m ⟨_, _, hm, _⟩
  exact hm.symm.trans hf

end ECParity.Euler
