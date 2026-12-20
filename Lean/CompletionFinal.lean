import CompletionPack
import Parity.Certificate

namespace ECParity.Euler

/-- The unique completion and its unique natural rank/order witness, with both sign identities. -/
theorem unique_completed_parity (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    CompletedRankParity E := by
  refine unique_completed_parity_of_rank E ?_
  obtain ⟨L, n, hL, ho, hr, _⟩ := parity_certificate E
  exact ⟨L, n, hL, ho, hr⟩

end ECParity.Euler
