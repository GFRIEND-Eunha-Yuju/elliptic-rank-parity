import PrimeMirror

/-! Independent signature, action orientation and unramified component checks. -/

open OAI.NumberTheory.RankCircuits.XL
open Auto Classic Classic.Music

-- Check the whole declaration as a term, with no arguments or premises supplied.
example : ∀ {N : ℕ} [NeZero N] {p : Nat.Primes} {t : Music},
    Flagged N t → N.factorization p.val = 1 →
    (∀ q : Nat.Primes, q ≠ p → N.factorization q.val = 0) →
    irat (mirror N) • t = Wq p 1 • t := @ECParity.Prime.mirrorAt

-- Independently recover the right factor by multiplying back on the left.
example (g w : GA) (t : Music) (h : (w⁻¹ * g) • t = t) : g • t = w • t := by
  calc
    g • t = (w * (w⁻¹ * g)) • t := by rw [mul_inv_cancel_left]
    _ = w • t := by rw [mul_smul, h]

-- Away from p, the local representative at exponent zero contributes an inverse turn.
example (p q : Nat.Primes) (h : q ≠ p) (k : Kq q) :
    (evG q (Wq p 1))⁻¹ * (Auto.Hecke.w q 0 * kin q k) =
      kin q ((GL2.turn : Kq q)⁻¹ * k) := by
  simp [Wq, evG_hereG_ne h, Auto.Hecke.w]

#check @ECParity.Prime.mirrorAt
#print axioms ECParity.Prime.mirrorAt
