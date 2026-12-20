# Rank parity from the central order of an elliptic L-function

**Taoyu Zhu · Expository note · 20 December 2026**

[Read the five-page paper](main.pdf) · [LaTeX source](main.tex) · [Checksums](SHA256SUMS)

For an elliptic curve $E/\mathbb{Q}$, let $w(E)$ denote the sign of the functional equation of the completed Hasse–Weil $L$-function. This note gives the classical deduction

$$
(-1)^{\operatorname{rank} E(\mathbb{Q})}
= (-1)^{\operatorname{ord}_{s=1} L(E,s)} = w(E).
$$

**What is assumed from the literature?** The first equality uses the rank equality stated in [OpenAI's preprint, Theorem 1.1, p. 1](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026/paper.pdf). The deduction is complete with that cited input. It is neither an independent proof of the rank equality nor a claim of priority for parity. A [companion preprint, Corollary 30.2, p. 600](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/paper.pdf) already states parity over number fields by a different argument.

## Reading the proof

- **Section 2, pp. 2–3.** The Euler product is nonzero at 5, so the central order is finite. Near 1 the completion factor is a holomorphic unit. If the first nonzero term is $c t^m$, reflection sends it to $(-1)^m c t^m$. Comparing coefficients gives the second equality above, even when the central value is zero. Theorem 2.5 also proves uniqueness of the entire completion, scale and sign.
- **Section 3, p. 4.** Corollary 3.1 matches the Euler factors, including those at bad primes, before using the cited rank theorem. Two explicit nodal reductions give examples with opposite signs.
- **Section 4, p. 5.** The verification statement distinguishes the analytic argument, the implication with an explicit arithmetic premise and the still incomplete end-to-end replay.

## Verification status of this edition

This is the **paper release**, not a release of a fully verified Lean proof. Lean has checked the analytic argument and the implication with the rank equality as an explicit premise. The upstream rank proof has not yet completed local replay. A separate check of the example arithmetic does not establish the local root-number formula. No independent formal identification with a product of local epsilon factors or with the minimal conductor is claimed.

The main development targets Lean 4.34.1, [mathlib `d13f23b`](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) and [openai/math `25d68c0`](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean). See the [upstream Lean guide](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/386.md). This edition contains no proof binaries or third-party source trees.

## Rebuild the paper

With a TeX Live installation including `latexmk`, `newtx`, `microtype`, `tikz` and `fancyhdr`, run in this directory:

```sh
sha256sum -c SHA256SUMS  # use shasum -a 256 -c SHA256SUMS on macOS
latexmk -pdf -halt-on-error -interaction=nonstopmode main.tex
```

The checksums identify the distributed files; a different TeX installation may produce different PDF bytes. The manuscript includes an AI disclosure and acknowledgements. The author thanks GFRIEND for inspiration and encouragement.
