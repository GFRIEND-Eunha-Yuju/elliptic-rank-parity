# Inputs and attribution

The analytic and bridge files concern a deduction from upstream work. The arithmetic theorem and modularity are **not** attributed to the author of the note. The upstream implementation, the note and the reproducibility checks have different roles.

| Input | Pinned revision | Role |
|---|---|---|
| [OpenAI Math](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean) | `25d68c071b4859f800ddbe07a3d51f37830104d2` | Hasse–Weil definitions, modularity and the rank theorem `BSD.RADCOM.main` |
| [Lean](https://github.com/leanprover/lean4/tree/5045d0056413266e57c625dcd7c365b10e377c52) | `5045d0056413266e57c625dcd7c365b10e377c52` | Compiler and kernel, 4.34.1 |
| [mathlib](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) | `d13f23b723b8a846827a245b89c10fc7d3f11612` | Elliptic curves, local polynomials, analytic order, module rank |
| [Nero-Lean](https://github.com/Nero-17/Nero-Lean/tree/18275034af1c8d8142f03514ddb24e9cce0b3839) | `18275034af1c8d8142f03514ddb24e9cce0b3839` | Dependency-graph audit, not a proof checker |
| [Neroli Scientific Writing](https://github.com/Nero-17/neroli-scientific-writing/tree/30754386c9c58ad5e8f6fe9639bd3e38df348c15) | `30754386c9c58ad5e8f6fe9639bd3e38df348c15` | Manuscript workflow |

The selected upstream closure is the 14,599 Lean source modules reachable from `OAI.NumberTheory.BSD.RADCOM`, with four metadata files. The manifest SHA-256 is `c3f23ea491f8c4201a7e5459eb07fb39fa1f6c24079a05842aeb90330d4ec467`. `verify.py` specifies exactly how the digest is computed. This does not identify an arbitrary Git checkout or the full upstream repository.

This package does not redistribute the source trees, toolchains, caches or compiled objects of those projects. Obtain them from their respective projects under their own terms; in particular, see the [license in the pinned upstream Lean directory](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/LICENSE). No upstream license is assigned to the author's manuscript by this statement. The manuscript discloses the use of AI assistance and acknowledges GFRIEND.
