import OAI.NumberTheory.RankCircuits.LT.Coda

/-! A single atlas matching the local polynomials and supporting a nonzero lead. -/

namespace ECParity.Prime

open OAI.NumberTheory.RankCircuits
open XL.Classic CongruenceSubgroup
open OAI.NumberTheory.Transcendence.MixedTate.Modular (gamma_le_gamma1)
open scoped XL.Assembly

/-- The level in `StrongAt` is the level of the exhibited lead. The initial
cusp form supplies weak modularity, not an identification of its level with `N`. -/
theorem matchedLead (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ A : Atlas, (∀ q : Nat.Primes,
      (E.baseChange (Padic q.val)).localPolynomial (PadicInt q.val) = A.poly q) ∧
      A.Pervasive ∧ ∃ (N : ℕ) (_ : NeZero N) (f : Music),
        A.StrongAt N ∧ Music.Lead A N f ∧ f ≠ 0 := by
  let : XL.Seed.Might := LT.might
  let : XL.Gal.TW := XL.Seed.auxiliary
  let : XL.EC.Spinnaker := XL.EC.spinnaker
  let : XL.Seed.Octagon := XL.Seed.octagon
  obtain ⟨A, m, poly⟩ := XL.Reef.Ledge.matchPoly E
  have per : A.Pervasive := XL.EC.pervasive m
  obtain ⟨M, hM⟩ := XL.EC.strong m
  have weak : A.WeakMod := by
    let : NeZero M := ⟨hM.pos.ne'⟩
    obtain ⟨g, hs, _⟩ := hM.cusp
    let g' : ModularForm (Gamma0 M) 2 := g
    obtain ⟨u, hu, _⟩ := Tone.ofForm
      ((gamma_le_gamma1 M).trans (Gamma1_in_Gamma0 M)) g'
    have score : Score u.val (fun n => (A.coeff n : ℂ)) := hu.symm ▸ hs
    -- At cutoff zero no coefficient is discarded.
    refine A.weakMod_iff.mpr ⟨0, u, ?_⟩
    simpa only [Atlas.cut, rough_all, ite_true] using score
  obtain ⟨N, hN, f, hf, ne⟩ := Music.lead weak
  let : NeZero N := hN
  exact ⟨A, poly, per, N, hN, f, hf.strong ne per, hf, ne⟩

end ECParity.Prime
