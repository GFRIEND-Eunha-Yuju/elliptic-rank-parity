# Parity Conjecture for Elliptic Curves (1966)

**Question.** Can we tell whether the rank of an elliptic curve over the rationals is even or odd without computing the rank? The conjecture says that the sign in its functional equation gives the answer: $+1$ means even and $-1$ means odd.

**This work.** The note and Lean 4 formalisation derive this rule from the equality of algebraic and analytic rank. Two examples show how the signs differ for curves of levels 11 and 37. The date in the title refers to [Birch and Stephens’ 1966 study](https://doi.org/10.1016/0040-9383(66)90021-8) of special families of curves.

**Taoyu Zhu**<sup>1,2</sup> · Expository note and Lean formalisation · 20 December 2026<br>
<sup>1</sup> Biomedical Pioneering Innovation Center (BIOPIC), Peking University, Beijing 100871, China<br>
<sup>2</sup> Ourproof

[Rank parity from the central order of an elliptic L-function (PDF)](main.pdf) · [LaTeX](main.tex) · [Main theorem](Lean/Article.lean) · [Paper ↔ Lean](Lean/THEOREMS.md) · [Reproduce](Lean/REPRODUCE.md) · [Checksums](SHA256SUMS)

## The parity formula

For every elliptic curve over the rationals, the sign of the completed Hasse–Weil functional equation is

$$
w(E)=(-1)^{\operatorname{ord}_{s=1}L(E,s)}=(-1)^{\operatorname{rank}E(\mathbb Q)}.
$$

The first equality follows by comparing the first nonzero terms at the centre. The second uses the rank equality in [OpenAI's preprint, Theorem 1.1](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026/paper.pdf). This is a formalisation of a classical deduction, not a new proof of the rank theorem or a priority claim for parity. A [companion preprint, Corollary 30.2](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/paper.pdf) already gives parity over number fields by a different route.

## What the formal proof establishes

- [`ECParity.rank_parity`](Lean/Article.lean) gives a unique natural number representing both the cardinal rank of the rational point group and its `finrank`. For every complex scalar, it characterises when a completion with that scalar exists. The statement takes neither the rank equality nor a sign as a hypothesis.
- [`sign_eq`](Lean/Parity/EulerBridge.lean) isolates the arithmetic premise. [`parity`](Lean/Parity/Full.lean) applies the upstream proof `OAI.NumberTheory.BSD.RADCOM.main`. [`parity_with_continuations`](Lean/PaperParity.lean) also identifies the central order for every meromorphic representative of the same Euler product.
- The sign is defined from the Euler product at **all** primes and a functional equation with a positive integer scale, independently of rank. Uniqueness identifies this sign with that of the classical conductor-level completion. The general arithmetic conductor formula and a product of local epsilon factors are not independently formalised here.

| Curve | Scale | Sign | Central order | Rank |
|---|---:|---:|---|---|
| $y^2+y=x^3-x^2$ | 11 | +1 | even | even |
| $y^2+y=x^3-x$ | 37 | −1 | odd | odd |

The [signs](Lean/PrimeSigns.lean) and [central orders](Lean/PrimeOrders.lean) do not use rank. The [rank conclusions](Lean/PrimeRanks.lean) use the rank theorem. Neither row asserts the exact rank.

## Verification

With Lean 4.34.1 and prebuilt mathlib and dependencies, the [upstream source rebuild](Lean/evidence/upstream.json) passed for all 14,599 selected modules. The [local verification](Lean/evidence/report.json) used those sealed objects to compile all 48 local modules with warnings as errors and replay each with `leanchecker`. The 19 groups check 156 named axiom lists covering 139 distinct declarations. The [main theorem's output](Lean/evidence/logs/Article.log) lists exactly `propext`, `Classical.choice` and `Quot.sound`.

See [inputs and attribution](Lean/SOURCES.md), [how to read the evidence](Lean/evidence/README.md) and [reproduction steps A and B](Lean/REPRODUCE.md). No third-party source tree or compiled cache is bundled. The paper describes the use of AI assistance.

```sh
sha256sum -c SHA256SUMS  # macOS: shasum -a 256 -c SHA256SUMS
python3 -B Lean/test_audit.py  # parser regression tests only
latexmk -pdf -halt-on-error -interaction=nonstopmode main.tex
```

Rebuilding the paper requires a TeX installation including `newtx`, `microtype`, `tikz` and `fancyhdr`. PDF bytes may differ across installations.

## Acknowledgements

The author thanks the contributors to the [Goldbach Open Conjecture Platform](https://www.goldbach.tech/) and the Zhihu AI4S Community. On a personal note, the author is grateful to Sowon, Yerin, Eunha, Yuju, SinB and Umji of GFRIEND for eleven years of companionship through their music.
