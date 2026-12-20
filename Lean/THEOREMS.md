# Rank parity from the central order: a guide to the Lean theorems

## Main theorem

[**`ECParity.rank_parity`**](Article.lean) applies to every elliptic Weierstrass curve $E/\mathbb Q$. There is a **unique** $n\in\mathbb N$ such that the cardinal rank of $E(\mathbb Q)$ is the finite cardinal $n$, its `Module.finrank` over $\mathbb Z$ is $n$, and $(-1)^n$ equals `Euler.rootNumber E`. The group `E.toAffine.Point` includes the point at infinity.

The same theorem characterizes **every** complex scalar $w$: a completion with scalar $w$ exists **if and only if** $(-1)^n=w$. Here a completion consists of entire functions $L,\Lambda$ and a positive integer $N$ satisfying

- $L$ represents the Euler product over **all** rational primes on $\operatorname{Re}(s)>3/2$, as in [`Inspection.EulerContinuation`](ExactAudit.lean);
- $\Lambda(s)=N^{s/2}(2\pi)^{-s}\Gamma(s)L(s)$ on $\operatorname{Re}(s)>0$;
- $\Lambda(2-s)=w\Lambda(s)$ on $\mathbb C$.

Neither a sign nor a conductor is an input. The rank equality comes from the cited rank theorem, not from the functional equation.

## Correspondence with the paper

Declaration names below are relative to `ECParity`.

| Paper | Lean declarations | Mathematical content |
|---|---|---|
| Definition 1.1 | [`Euler.euler_product_iff`](PaperParity.lean), [`Euler.IsSign`](Parity/Sign.lean), [`Euler.signed_completion`, `Euler.rootNumber`](Parity/Modular.lean) | The product agrees definitionally with `HW.Euler`, including bad factors. Modularity gives a completion; its sign is chosen without reference to rank. |
| Lemma 2.1 | [`sign_of_reflection`](Parity/Reflection.lean) | For a meromorphic germ of finite nonnegative order $m$, reflection gives $(-1)^m=w$. Substitution of $2-s$ reverses the displayed equation without changing $w$. |
| Lemma 2.2 | [`continuation_germ_and_order`](Continuation434.lean) | Meromorphic functions on the plane agreeing on the Euler half-plane agree near 1 off the centre and have equal orders. Their assigned values at 1 need not agree. |
| Lemma 2.3 | [`Nonzero.euler_five`, `Nonzero.finite_order`](Parity/Nonzero.lean) | The local factors give $L(5)\ne0$ from the product alone. Entireness then implies finite central order. |
| Theorem 2.4 | [`completed_order`](Parity/Completion.lean), [`Euler.analytic_parity`, `Euler.order_and_rootNumber`](Parity/Analytic.lean) | Completion preserves order at 1. For any entire Euler representative, every admissible sign is $(-1)^{\operatorname{ord}_1 L}$. No rank theorem is used. |
| Theorem 2.5 | [`Euler.unique_completed_data`](Canonical.lean), [`Euler.IsCompletedTuple`](CompletionPack.lean) | Exactly one quadruple $(L,\Lambda,N,w)$ meets the conditions above. Neither rank nor a restriction to two possible scalars enters the predicate. |
| Corollary 3.1 | [`Euler.sign_eq`](Parity/EulerBridge.lean), [`Euler.parity`, `Euler.parity_for_every_sign`](Parity/Full.lean) | The conditional deduction takes `BSD.MainStatement` and a completion with sign $w$. The instantiated theorems use `BSD.RADCOM.main` for the rank equality on the same $L$. |
| After Corollary 3.1 | [`Euler.rank_parity_iff_mod_two`](Canonical.lean) | Given finite rank and order witnesses, parity is equivalent to their congruence modulo two. The equivalence alone does not prove the congruence. |

**Combined statement.** [`Euler.parity_with_continuations`](PaperParity.lean) gives the unique tuple and a unique natural number witnessing rank and central order. Every meromorphic representative of the same product has that order and agrees with the entire representative on a punctured neighbourhood of 1. [`Euler.unique_completed_parity_of_rank`](CompletionPack.lean) takes a rank–order witness for one entire representative; [`Euler.unique_completed_parity`](CompletionFinal.lean) supplies it via [`Euler.parity_certificate`](Parity/Certificate.lean).

**Scale and the usual root number.** The classical completion at the arithmetic conductor satisfies the same conditions. By Theorem 2.5 its scalar is therefore the formal `rootNumber`. This comparison uses the classical conductor-level result; the general identification of the scale with an independently defined arithmetic conductor is not a separate Lean theorem here.

## Example 3.2: two nodes with opposite signs

| [Model](Local434/Models.lean) | Discriminant and node | Tangent slopes | Bad denominator, $X=p^{-s}$ | Fricke eigenvalue | Scale and sign | Rank parity |
|---|---|---|---|---|---|---|
| $y^2+y=x^3-x^2$ | $-11$, $(8,5)$ | $\pm1$, split | $1-X$ | $-1$ | $(11,+1)$ | even |
| $y^2+y=x^3-x$ | $37$, $(5,18)$ | $\pm\sqrt{15}$, nonsplit | $1+X$ | $+1$ | $(37,-1)$ | odd |

- **Geometry and reduction.** [`PrimeGeometry.E11_directions`, `PrimeGeometry.E37_algebraicClosure`](PrimeGeometry.lean) describe the two distinct tangents in each case. At 37 neither is rational. Independently, [`E11_localPolynomial`, `E37_localPolynomial`](Local434/Euler.lean) use the reduction tests on the chosen minimal models.
- **Signs and orders.** For the bad denominator $1-aX$, [`Prime.primeForm`](PrimeForm.lean) gives level $p$ and Fricke eigenvalue $\lambda=-a$. [`Prime.cadenceOfScore`](PrimeCadence.lean) uses the Mellin functional equation to give $w=-\lambda=a$. [`Prime.scaleSign11`, `Prime.scaleSign37`](PrimeSigns.lean) fix both entries for every completion. [`Prime.order11`, `Prime.order37`, `Prime.centralZero37`](PrimeOrders.lean) give even and odd central orders respectively and vanishing at 1 for the second curve, without the rank theorem.
- **Ranks.** [`Prime.rank11`, `Prime.rank37`](PrimeRanks.lean) use the rank certificate to obtain finite even and odd ranks. Neither exact rank is asserted.

The general product formula for local root numbers and the comparison with rank parity over number fields are literature background, not steps in these deductions over $\mathbb Q$.
