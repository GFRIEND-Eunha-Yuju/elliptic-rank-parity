# Errata and deviations

This record distinguishes an erratum, a defect in a pinned mathematical source, from a deviation, an intentional change to a source statement or proof route. Counts are distinct recorded entries, not repeated occurrences. Locations refer to the labeled results in this release's `main.tex` and to Theorem 1.1 in the pinned OpenAI preprint. The audit covers the results mapped in [`Lean/THEOREMS.md`](../Lean/THEOREMS.md); it is not a review of every background or example citation. No erratum affects the main results in this note.

| Source | Errata | Deviations |
|---|---:|---:|
| This note, `main.tex`, release dated 20 December 2026 | 0 | 0 |
| OpenAI, *On the Birch and Swinnerton-Dyer conjecture for elliptic curves over Q*, Theorem 1.1, repository snapshot [`25d68c071b48`](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2) | 0 | 0 |
| **Total** | **0** | **0** |

## This note

### Errata

None recorded for Definition 1.1, Lemmas 2.1–2.3, Theorems 2.4–2.5, Corollary 3.1, or Example 3.2. The release's theorem-to-Lean correspondence is in [`Lean/THEOREMS.md`](../Lean/THEOREMS.md). The axiom audit for the main theorem reports only `propext`, `Classical.choice`, and `Quot.sound`.

### Deviations

None recorded between the labeled statements and proof routes in the note and the corresponding Lean development. The note states that the rank equality is an external input and that the formalization does not independently derive the general arithmetic conductor from local factors or formalize the product of local epsilon factors. These are declared scope limits, not undocumented changes to a claimed proof.

## OpenAI preprint

### Errata

None recorded for Theorem 1.1, the rank equality used in Corollary 3.1.

### Deviations

None recorded in the theorem statement used by this project. The note invokes `OAI.NumberTheory.BSD.RADCOM.main`, the pinned Lean implementation corresponding to the cited theorem. The project rebuilt the 14,599 selected upstream source modules; this record does not claim a new proof of that upstream rank theorem.
