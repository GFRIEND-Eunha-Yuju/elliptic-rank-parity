module
public import OAI.NumberTheory.RankCircuits.XL.Classic.Mirror

/-! At prime level the global Fricke action is the single local Atkin--Lehner action. -/

public section

open OAI.NumberTheory.RankCircuits.XL
open Auto Classic Classic.Music

namespace ECParity.Prime

/-- Compare the actions on a level-fixed form, without assuming it is an eigenform. -/
theorem mirrorAt {N : ℕ} [NeZero N] {p : Nat.Primes} {t : Music}
    (ht : Flagged N t) (h1 : N.factorization p.val = 1)
    (h0 : ∀ q : Nat.Primes, q ≠ p → N.factorization q.val = 0) :
    irat (mirror N) • t = Wq p 1 • t := by
  -- The stabilizer factor must be on the right: mirror = Wq * k.
  have hright : (Wq p 1)⁻¹ * irat (mirror N) ∈ (Level.gamma0 N).ga := by
    apply (Level.mem_ga_iff ..).mpr
    intro q
    obtain ⟨k, hk, e⟩ := mirror_local N q
    rw [map_mul, map_inv, evG_irat, e, Wq]
    by_cases h : q = p
    · subst q
      rw [evG_hereG, h1, inv_mul_cancel_left]
      exact ⟨k, hk, rfl⟩
    · -- Only the component of Wq is trivial here. The residual w q 0 is integral.
      rw [evG_hereG_ne h, inv_one, one_mul, Level.gamma0_apply, h0 q h, flag_zero]
      refine ⟨(GL2.turn : Kq q)⁻¹ * k, Subgroup.mem_top _, ?_⟩
      rw [map_mul, map_inv, kin_turn, Auto.Hecke.w, pow_zero, map_one, mul_one]
  have hfixed := Fixed.eq ht hright
  rw [mul_smul] at hfixed
  exact inv_smul_eq_iff.mp hfixed

end ECParity.Prime
