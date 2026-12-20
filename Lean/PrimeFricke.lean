import OAI.NumberTheory.RankCircuits.XL.Assembly
import OAI.NumberTheory.RankCircuits.XL.Classic.Mirror
import OAI.NumberTheory.RankCircuits.XL.Classic.Notes
import OAI.NumberTheory.RankCircuits.XL.Classic.Score
import OAI.NumberTheory.RankCircuits.XL.Classic.Song

/-! Normalize a nonzero lead and retain its specific Fricke eigenvalue. -/
namespace ECParity.Prime
open OAI.NumberTheory.RankCircuits
open XL XL.Auto XL.Classic XL.Classic.Music
open CongruenceSubgroup UpperHalfPlane
open OAI.NumberTheory.Transcendence.MixedTate.Modular (fricke)
open scoped XL XL.Assembly Classical

/-- The local comparison is used only on the normalized copy of the given lead. -/
theorem prime_fricke {A : Atlas} {N : ℕ} [NeZero N] {p : Nat.Primes} {f : Music}
    (hf : Lead A N f) (ne : f ≠ 0) (per : A.Pervasive) (h1 : N.factorization p.val = 1)
    (mirrorAction : ∀ {t : Music}, Flagged N t → irat (mirror N) • t = Wq p 1 • t) :
    ∃ F : CuspForm (Gamma0 N) 2, Score F A.tune ∧
      fricke N F = -(A.trace p : ℂ) • (F : ℍ → ℂ) := by
  have hfirst := hf.first ne per
  let t := (note 1 f)⁻¹ • f
  have ht : Lead A N t := hf.smul _
  have nt : t ≠ 0 := smul_ne_zero (inv_ne_zero hfirst) ne
  refine ⟨(t 1).cuspForm ht.level.tone (ht.cusp 1), ?_, ?_⟩
  · have e : notes t = A.tune := by
      funext n
      unfold t Atlas.tune
      rw [← note_eq, map_smul, hf.melody ne per n, smul_eq_mul,
        mul_left_comm, inv_mul_cancel₀ hfirst, mul_one]
    rw [← e]
    exact ht.level.sheet.score
  · obtain ⟨_, _, hu⟩ := ht.mult nt per h1
    rw [(ht.fresh h1).up_one] at hu
    have hw : Wq p 1 • t = -(A.trace p : ℂ) • t := by
      rw [_root_.neg_smul (A.trace p : ℂ) t, ← hu, neg_neg]
    rw [Tone.coe_cuspForm, ← mirror_eval, mirrorAction ht.level, hw, Sect.smul_apply, map_smul]

end ECParity.Prime
