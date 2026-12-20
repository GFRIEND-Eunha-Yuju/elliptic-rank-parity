import PrimeOrders
import Parity.Certificate

/-! Concrete arithmetic consequences. Only this last step uses the upstream
rank theorem. Neither example claims the exact rank. -/
namespace ECParity.Prime
open ECParity.Euler

local instance : (E11 ℚ).IsElliptic := E11_elliptic
local instance : (E37 ℚ).IsElliptic := E37_elliptic

/-- The rank is a finite even cardinal, not merely a `finrank` default. -/
theorem rank11 : ∃ n : ℕ, Module.rank ℤ (E11 ℚ).toAffine.Point = (n : Cardinal) ∧
    Module.finrank ℤ (E11 ℚ).toAffine.Point = n ∧ Even n := by
  obtain ⟨L, n, hL, hn, hr, _⟩ := parity_certificate (E11 ℚ)
  obtain ⟨m, hm, he⟩ := order11 hL
  have eq : n = m := by exact_mod_cast hn.symm.trans hm
  exact ⟨n, hr, Module.finrank_eq_of_rank_eq hr, eq.symm ▸ he⟩

/-- The rank is a finite odd cardinal. -/
theorem rank37 : ∃ n : ℕ, Module.rank ℤ (E37 ℚ).toAffine.Point = (n : Cardinal) ∧
    Module.finrank ℤ (E37 ℚ).toAffine.Point = n ∧ Odd n := by
  obtain ⟨L, n, hL, hn, hr, _⟩ := parity_certificate (E37 ℚ)
  obtain ⟨m, hm, ho⟩ := order37 hL
  have eq : n = m := by exact_mod_cast hn.symm.trans hm
  exact ⟨n, hr, Module.finrank_eq_of_rank_eq hr, eq.symm ▸ ho⟩

theorem even11 : Even (Module.finrank ℤ (E11 ℚ).toAffine.Point) := by
  obtain ⟨_, _, hf, he⟩ := rank11
  exact hf.symm ▸ he

theorem odd37 : Odd (Module.finrank ℤ (E37 ℚ).toAffine.Point) := by
  obtain ⟨_, _, hf, ho⟩ := rank37
  exact hf.symm ▸ ho

end ECParity.Prime
