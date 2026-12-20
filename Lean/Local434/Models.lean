import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
import Mathlib.NumberTheory.Padics.RingHoms

/-! # Reduction of the original equations over all rational primes

The inequalities use the multiplicative valuation of `WeierstrassCurve.IsMinimal`.
No choice of a new equation is made in these two classifications.
-/
namespace ECParity
open WeierstrassCurve IsDedekindDomain.HeightOneSpectrum IsDiscreteValuationRing

/-- The equation y² + y = x³ − x². -/
def E11 (R : Type*) [CommRing R] : WeierstrassCurve R := ⟨0, -1, 1, 0, 0⟩

/-- The equation y² + y = x³ − x. -/
def E37 (R : Type*) [CommRing R] : WeierstrassCurve R := ⟨0, 0, 1, -1, 0⟩

theorem E11_elliptic : (E11 ℚ).IsElliptic := by
  rw [isElliptic_iff, isUnit_iff_ne_zero]
  norm_num [E11, Δ, b₂, b₄, b₆, b₈]

theorem E37_elliptic : (E37 ℚ).IsElliptic := by
  rw [isElliptic_iff, isUnit_iff_ne_zero]
  norm_num [E37, Δ, b₂, b₄, b₆, b₈]

section Criteria
variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
variable (W : WeierstrassCurve K) [WeierstrassCurve.IsIntegral R W]

private theorem minimal_unit_delta (h : valuation K (maximalIdeal R) W.Δ = 1) :
    IsMinimal R W := by
  refine ⟨⟨by simp only [one_smul]; infer_instance, ?_⟩⟩
  intro C hC _
  simp only [one_smul]
  change (valuation_Δ_aux R (C • W)).val ≤ (valuation_Δ_aux R W).val
  rw [valuation_Δ_aux_eq_of_isIntegral R W, h]
  exact (valuation_Δ_aux R (C • W)).property

private theorem minimal_unit_c₄ (h : valuation K (maximalIdeal R) W.c₄ = 1) :
    IsMinimal R W := by
  refine ⟨⟨by simp only [one_smul]; infer_instance, ?_⟩⟩
  intro C hC _
  have hb : valuation K (maximalIdeal R) (algebraMap R K (integralModel R (C • W)).c₄) ≤ 1 :=
    valuation_le_one (K := K) (maximalIdeal R) (integralModel R (C • W)).c₄
  rw [integralModel_c₄_eq, variableChange_c₄, map_mul, map_pow, h, mul_one] at hb
  simp only [one_smul]
  change (valuation_Δ_aux R (C • W)).val ≤ (valuation_Δ_aux R W).val
  rw [valuation_Δ_aux_eq_of_isIntegral, valuation_Δ_aux_eq_of_isIntegral,
    variableChange_Δ, map_mul, map_pow, show 12 = 4 * 3 by rfl, pow_mul]
  exact mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hb)
end Criteria

section Padic
variable (p : ℕ) [Fact p.Prime]

private theorem val_nat_lt_one_iff (n : ℕ) :
    valuation ℚ_[p] (maximalIdeal ℤ_[p]) (n : ℚ_[p]) < 1 ↔ p ∣ n := by
  have h := valuation_lt_one_iff_mem (K := ℚ_[p]) (maximalIdeal ℤ_[p]) (n : ℤ_[p])
  change valuation ℚ_[p] (maximalIdeal ℤ_[p]) (algebraMap ℤ_[p] ℚ_[p] (n : ℤ_[p])) < 1 ↔ _ at h
  rw [map_natCast] at h
  rw [h]
  change (n : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] ↔ _
  rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_natCast, CharP.cast_eq_zero_iff (ZMod p) p]

private theorem val_nat_eq_one (n : ℕ) (hn : ¬ p ∣ n) :
    valuation ℚ_[p] (maximalIdeal ℤ_[p]) (n : ℚ_[p]) = 1 := by
  have h : valuation ℚ_[p] (maximalIdeal ℤ_[p]) (algebraMap ℤ_[p] ℚ_[p] (n : ℤ_[p])) ≤ 1 :=
    valuation_le_one (K := ℚ_[p]) (maximalIdeal ℤ_[p]) (n : ℤ_[p])
  rw [map_natCast] at h
  exact h.antisymm (not_lt.mp (mt (val_nat_lt_one_iff p n).mp hn))

private theorem classify (q : ℕ) (hq : q.Prime) (W : WeierstrassCurve ℚ_[p])
    [WeierstrassCurve.IsIntegral ℤ_[p] W]
    (hd : valuation ℚ_[p] (maximalIdeal ℤ_[p]) W.Δ =
      valuation ℚ_[p] (maximalIdeal ℤ_[p]) (q : ℚ_[p]))
    (hc : p = q → valuation ℚ_[p] (maximalIdeal ℤ_[p]) W.c₄ = 1) :
    IsMinimal ℤ_[p] W ∧ (HasGoodReduction ℤ_[p] W ↔ p ≠ q) ∧
      (HasMultiplicativeReduction ℤ_[p] W ↔ p = q) := by
  have he := Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) hq
  by_cases hp : p = q
  · have hlt := (val_nat_lt_one_iff p q).mpr (he.mpr hp)
    rw [← hd] at hlt
    have hm := minimal_unit_c₄ ℤ_[p] W (hc hp)
    have hmred : HasMultiplicativeReduction ℤ_[p] W := ⟨hlt, hc hp⟩
    exact ⟨hm, iff_of_false hmred.not_hasGoodReduction (not_not.mpr hp), iff_of_true hmred hp⟩
  · have hu := hd.trans (val_nat_eq_one p q (mt he.mp hp))
    have hm := minimal_unit_delta ℤ_[p] W hu
    have hg : HasGoodReduction ℤ_[p] W := ⟨hu⟩
    exact ⟨hm, iff_of_true hg hp, iff_of_false hg.not_hasMultiplicativeReduction hp⟩

theorem E11_baseChange : (E11 ℚ).baseChange ℚ_[p] = E11 ℚ_[p] := by
  simp [baseChange, WeierstrassCurve.map, E11]

theorem E37_baseChange : (E37 ℚ).baseChange ℚ_[p] = E37 ℚ_[p] := by
  simp [baseChange, WeierstrassCurve.map, E37]

/-- Classification on the displayed E11 equation itself, after base change from ℚ. -/
theorem E11_reduction :
    IsMinimal ℤ_[p] ((E11 ℚ).baseChange ℚ_[p]) ∧
    (HasGoodReduction ℤ_[p] ((E11 ℚ).baseChange ℚ_[p]) ↔ p ≠ 11) ∧
    (HasMultiplicativeReduction ℤ_[p] ((E11 ℚ).baseChange ℚ_[p]) ↔ p = 11) := by
  rw [E11_baseChange]
  have hi : WeierstrassCurve.IsIntegral ℤ_[p] (E11 ℚ_[p]) :=
    ⟨E11 ℤ_[p], by simp [baseChange, WeierstrassCurve.map, E11]⟩
  apply classify p 11 (by decide)
  · have h : (E11 ℚ_[p]).Δ = -11 := by norm_num [E11, Δ, b₂, b₄, b₆, b₈]
    rw [h]; simp
  · intro hp
    subst p
    have h : (E11 ℚ_[11]).c₄ = 16 := by norm_num [E11, c₄, b₂, b₄]
    rw [h]
    simpa using val_nat_eq_one 11 16 (by decide)

/-- Classification on the displayed E37 equation itself, after base change from ℚ. -/
theorem E37_reduction :
    IsMinimal ℤ_[p] ((E37 ℚ).baseChange ℚ_[p]) ∧
    (HasGoodReduction ℤ_[p] ((E37 ℚ).baseChange ℚ_[p]) ↔ p ≠ 37) ∧
    (HasMultiplicativeReduction ℤ_[p] ((E37 ℚ).baseChange ℚ_[p]) ↔ p = 37) := by
  rw [E37_baseChange]
  have hi : WeierstrassCurve.IsIntegral ℤ_[p] (E37 ℚ_[p]) :=
    ⟨E37 ℤ_[p], by simp [baseChange, WeierstrassCurve.map, E37]⟩
  apply classify p 37 (by decide)
  · have h : (E37 ℚ_[p]).Δ = 37 := by norm_num [E37, Δ, b₂, b₄, b₆, b₈]
    rw [h]; simp
  · intro hp
    subst p
    have h : (E37 ℚ_[37]).c₄ = 48 := by norm_num [E37, c₄, b₂, b₄]
    rw [h]
    simpa using val_nat_eq_one 37 48 (by decide)
end Padic
end ECParity
