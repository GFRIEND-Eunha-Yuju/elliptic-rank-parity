import Canonical
#check @ECParity.Euler.unique_completed_data
#check @ECParity.Euler.rank_parity_iff_mod_two
#print axioms ECParity.Euler.unique_completed_data
#print axioms ECParity.Euler.pow_neg_one_iff
#print axioms ECParity.Euler.rank_parity_iff_mod_two

open ECParity ECParity.Euler OAI.NumberTheory.RankCircuits
example : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
    ∃! d : (ℂ → ℂ) × (ℂ → ℂ) × ℕ × ℂ,
      HW.IsLFunction E d.1 ∧ Differentiable ℂ d.2.1 ∧ 0 < d.2.2.1 ∧
      (∀ s : ℂ, 0 < s.re → d.2.1 s = completed d.2.2.1 d.1 s) ∧
      (∀ s : ℂ, d.2.1 (2 - s) = d.2.2.2 * d.2.1 s) := @unique_completed_data
example : ∀ {E : WeierstrassCurve ℚ} [E.IsElliptic] {L : ℂ → ℂ} {r n : ℕ},
    HW.IsLFunction E L → Module.rank ℤ E.toAffine.Point = (r : Cardinal) →
    analyticOrderAt L 1 = n →
    (((-1 : ℂ) ^ Module.finrank ℤ E.toAffine.Point = rootNumber E) ↔ r % 2 = n % 2) :=
  @rank_parity_iff_mod_two
