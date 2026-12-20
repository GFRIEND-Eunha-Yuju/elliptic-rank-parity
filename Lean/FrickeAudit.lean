import PrimeFricke

open OAI.NumberTheory.RankCircuits
open XL XL.Auto XL.Classic XL.Classic.Music
open CongruenceSubgroup UpperHalfPlane
open OAI.NumberTheory.Transcendence.MixedTate.Modular (fricke)
open scoped XL XL.Assembly Classical

#synth Sys.Euler
#check @ECParity.Prime.prime_fricke
example : ∀ {A : Atlas} {N : ℕ} [NeZero N] {p : Nat.Primes} {f : Music},
    Lead A N f → f ≠ 0 → A.Pervasive → N.factorization p.val = 1 →
    (∀ {t : Music}, Flagged N t → irat (mirror N) • t = Wq p 1 • t) →
    ∃ F : CuspForm (Gamma0 N) 2, Score F A.tune ∧
      fricke N F = -(A.trace p : ℂ) • (F : ℍ → ℂ) := @ECParity.Prime.prime_fricke
#print axioms ECParity.Prime.prime_fricke
