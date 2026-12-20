# Reproducing the Lean 4.34.1 development

Start in the distributed **`Lean/`** directory, beside `verify.py`, `check_all.py`, `lean-toolchain`, `tools/`, `Parity/` and `Local434/`. Stay there for all commands. This is a procedure, not a run record.

| Starting point | Required steps | What a pass establishes |
|---|---|---|
| Pinned source plus prebuilt external dependencies | **A, then B** | Recompile the entire selected OAI dependency graph, then strictly rebuild and individually replay every local Lean module. |
| Already authenticated full OAI objects plus the same source and dependencies | **B only** | Rebuild and individually replay the local library against those objects. No fresh upstream proof compilation. |

**`verify.py --stage full` alone is not the full local release check.** It builds the upstream closure and a local core. For `Article.lean` (`ECParity.rank_parity`), `PaperParity`, `Local434`, the prime examples and all audits, finish B. Neither path builds every project in the upstream repository.

## Prepare the inputs offline

Use Bash, Python 3.9+ with its standard library, Git, a UTF-8 environment and a filesystem supporting directory symlinks. The optional checksum commands below use GNU `sha256sum`. Supply the inputs yourself; the checkers neither download nor install dependencies. Authenticate the release, Python scripts and external inputs before executing them. No upstream object archive is assumed.

| Shell variable | Required value |
|---|---|
| `LEAN_BIN` | Actual installed toolchain `bin` directory with `lean` and, for B, its sibling `leanchecker`. Lean 4.34.1, commit `5045d0056413266e57c625dcd7c365b10e377c52`. |
| `UPSTREAM` | The **lowercase `lean/` subdirectory** of `openai/math` at `25d68c071b4859f800ddbe07a3d51f37830104d2`, containing `OAI/` and the four metadata files below. Not the checkout root or the local `Lean/`. |
| `MATHLIB` | A mathlib4 **Git checkout** at `d13f23b723b8a846827a245b89c10fc7d3f11612`, with its own manifest-pinned dependencies and compatible compiled libraries. |
| `FULL_OUT` | For A, a new, nonexistent output path. Keep this run intact for B. |
| `OBJECTS` | For B, a directory containing `OAI/` directly. A sets this to `FULL_OUT/objects`; for B alone set it explicitly as described below. |
| `CHECK_OUT` | For B, another new, nonexistent output path, separate from the first run. |

Use absolute physical paths without colons, no input aliases, and disjoint output directories outside all input trees. Do not put any scratch files under `Lean/`. Use a fresh output path after failure; neither script resumes. Keep inputs unchanged throughout. Use a clean shell with no injected Python, Lean or library search paths. The following setup is common to both paths; set the variables above before use.

```bash
set -eu
unset PYTHONPATH PYTHONHOME LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT
export PATH="${LEAN_BIN:?}:$PATH"
export PYTHONDONTWRITEBYTECODE=1
common=(--upstream "${UPSTREAM:?}" --mathlib "${MATHLIB:?}")
lean --print-prefix
lean --version
```

`lean --print-prefix` must resolve the intended installation from this working directory. Use `python3 -B -S` as shown: `verify.py` imports the adjacent `tools` package, so do not add `-I` to that invocation. There is no `--bin` or `--packages` option.

The mathlib object root is `$MATHLIB/.lake/build/lib/lean`. The directories in `$MATHLIB/.lake/packages/` must match **exactly** the names in mathlib's `lake-manifest.json`. Each must be a clean Git checkout at its recorded revision; prebuild needed libraries under each package's `.lake/build/lib/lean`. Use real, isolated library roots with no conflicting modules. `tools/environment.py:27–65` checks Git HEAD and tracked differences (scoped for mathlib), package inventory, root conflicts and unique nonempty direct import objects. A source archive without Git metadata will not suffice for mathlib. Tracked-file checks do not authenticate untracked files or compiled products.

## A. Recompile from the pinned OAI sources

These commands use the **full** stage. The first two are optional diagnostics. Only the third invocation builds proofs. A short stage is not a prerequisite for any other stage.

```bash
python3 -B -S verify.py "${common[@]}" --stage full --plan
python3 -B -S verify.py "${common[@]}" --stage full --preflight
python3 -B -S verify.py "${common[@]}" --stage full --jobs 2 --out "${FULL_OUT:?}"
OBJECTS="$FULL_OUT/objects"
```

- `--upstream` and `--mathlib` are required even for `--plan`. `--stage` defaults to `full`. `--jobs` is 1–48, default 2, the number of concurrent upstream modules; each Lean compilation uses `-j2`. Local core modules and audits then run serially. Use `--jobs 1` to limit concurrency.
- `--plan` checks local audit requests, the source lock and stage graph, then prints `SOURCE_PLAN_ONLY`. It does not test mathlib or run Lean. `--preflight` instead checks the external environment, fingerprints selected direct imports and uses Lean on stdin to import `Mathlib.AlgebraicGeometry.EllipticCurve.LFunction` and `Mathlib.Analysis.Analytic.Order` and check `analyticOrderAt`. It prints `PREFLIGHT_ONLY`. The two switches are mutually exclusive. Neither produces a build receipt or proves the stage.
- For a build, `--out` is required. Every stage first reads the entire RADCOM source closure. The stage selects which upstream modules to **compile**, not which sources to supply. Output objects precede the external libraries on `LEAN_PATH`; the upstream checkout's build cache is not used. The script runs Lean directly, with `-DautoImplicit=false` upstream and the two RADCOM compatibility options at `verify.py:94–97`. Local code uses `-DwarningAsError=true`.

### Exact stage coverage

Upstream root names below omit `OAI.NumberTheory.`. Counts refer to the pinned graph. Audit rows count requests, not necessarily distinct declarations.

| `--stage` | Upstream roots | OAI modules | Local modules with `-o` | Local audits without `-o` | Rows / distinct names |
|---|---|---:|---:|---:|---:|
| `bridge` | `BSD.Statement`, `RankCircuits.Arithmetic` | 3 | 4 | 1 | 5 / 5 |
| `analytic` | `RankCircuits.LT.Coda`, `RankCircuits.XL.Modularity` | 1,367 | 10 | 3 | 22 / 22 |
| `full` | `BSD.RADCOM` | 14,599 | 14 | 7 | 42 / 33 |

All stages build `Parity.Reflection`, `Parity.Completion` and `Parity.Sign`.

- **Bridge:** adds `Parity.EulerBridge` and `BridgeAudit`. This is a conditional implication, not a derivation of the arithmetic and analytic inputs.
- **Analytic:** adds `Parity.Scale`, `Parity.Nonzero`, `Parity.Rigidity`, `Parity.Modular`, `Parity.Analytic`, `Canonical`, `CompletionPack` and the `AnalyticAudit`, `CanonicalAudit`, `PackAudit` checks. It does not run the bridge or the final rank argument.
- **Full:** combines those two sets and adds `Parity.Full`, `Parity.Certificate`, `CompletionFinal` and the `FinalAudit`, `ExactAudit`, `JointAudit` checks. The upstream root is the implementation `BSD.RADCOM`, not a comparator challenge or a separate check of the `WeakBSD` wrapper.

`verify.py:118–142` selects these lists explicitly. Its local file snapshot covers top-level and `Parity/` Lean files plus selected support files, **not** `Local434/`; snapshotting a file does not compile it. `tools/expected.json` and `tools/axiom_check.py` check the ordered core names and allow only `propext`, `Classical.choice` and `Quot.sound` in matched rows. A does not run `leanchecker`.

Require exit zero, the matching `PASS:` label and a fresh `FULL_OUT/receipt.json` for the full build. Check `stage=full`, `checked=14599` (upstream count only), `modules`, `audits`, the pins and the audit log hashes in `evidence`. Compare `records` with the SHA-256 of `dag.json`, `commands.json`, `external.json`, `objects.sha256` and `logs.sha256`. Then check both inventories relative to the run directory:

```bash
( cd "$FULL_OUT" && sha256sum --quiet -c objects.sha256 && sha256sum --quiet -c logs.sha256 )
```

Keep the original directory layout and protect the receipt. `commands.json` is a record, not a script to execute; it can contain machine-specific paths. A `bridge` or `analytic` run cannot supply B.

## B. Accept the complete local library against verified objects

This is the second step after A or the only build step when the upstream objects are independently authenticated. Both pinned source trees and the prebuilt dependencies are still required. Set `OBJECTS` to the **parent of `OAI/`**, not `OAI/` itself, the run root, a local-only build, or a manifest file.

`check_all.py:59–85` accepts two cases, in this order:

1. **Sealed bytes.** The computed OAI object digest matches `sealed_oai_objects` in `tools/release.json` (`7137b5e50bbc004c3304cd94d34e8a8f8a29fe7d62ef3ec95774438b865ebc05`). No parent receipt is consulted on this branch, even if these bytes came from A.
2. **A different, locally reproduced full run.** The directory must be named `objects`, with `receipt.json` and `objects.sha256` in its parent. The script checks the full stage, upstream count, revision and source fields, the recorded manifest hash and the OAI entries against current bytes. **Authenticate that run separately.** This branch does not verify all receipt records, logs, commands or evidence of execution. A self-consistent receipt and manifest alone are not proof of origin.

Both cases require exactly the five recognized parts per OAI module: `.olean`, `.olean.private`, `.olean.server`, `.ir`, `.ir.sig` (72,995 files with these suffixes). Each must be nonempty and unaliased. The digest covers the sorted JSON mapping from relative names to SHA-256 values, using `check_all.py:22–27`, not the raw `objects.sha256` file. A lone `.olean` per module is insufficient.

```bash
python3 -B -S check_all.py "${common[@]}" --objects "${OBJECTS:?}" \
  --out "${CHECK_OUT:?}" --jobs 2
```

All four path options are required. `--jobs` defaults to 2 and accepts 1–16. There are no stage, plan or preflight switches here. The checker links only the verified `OAI/` subtree into a new search root, not the old local objects. It compiles all **48** local modules, including audits, with `-j2 -DwarningAsError=true -o …` in dependency order. It then runs `leanchecker --verbose MODULE` separately for every local module. Each successful replay must report exactly `replaying MODULE` after trimming. This is not an independent `leanchecker` pass over 14,599 upstream modules.

Require exit zero, `PASS: 48 strict builds and targeted replays; 156 axiom rows; 139 distinct names` and a new **`CHECK_OUT/report.json`**, not a second `receipt.json`. Inspect `result`, `upstream.origin`, `upstream.object_digest`, `compiled`, `replayed`, `audit_groups=19`, `named_rows=156`, `distinct_names=139` and `logs`. The logs are under `CHECK_OUT/logs/`; `CHECK_OUT/objects/` contains the local build, not a new OAI cache. `tools/release.json` fixes the 48-source inventory and exact per-group ordered names and axiom lists. Some declarations recur across groups; some use fewer than three axioms. Read the types and hypotheses separately, especially `Article.lean`; an axiom list alone does not specify a theorem.

## What the hashes do and do not establish

- `verify.py:29–48` checks 14,599 selected `.lean` files plus `lean-toolchain`, `lakefile.lean`, `lake-manifest.json` and `LICENSE`. For each relative path in sorted order the UTF-8 record is `sha256(file bytes)`, two spaces, `src/`, the path and LF. The concatenated SHA-256 is `c3f23ea491f8c4201a7e5459eb07fb39fa1f6c24079a05842aeb90330d4ec467`. This lock is independent of the absolute checkout path, but not of line endings or renamed files. It neither checks the upstream Git HEAD nor covers the entire repository.
- The release contract hash is `7782edbba3385fa8d5962e2790b7654e236a921ef24d84a945092a8701e6afe5`. It binds 48 Lean sources and five support files. Its hash is embedded in `check_all.py`, so authenticate the checker itself separately. Reviewed SHA-256: `check_all.py` = `2f3b244169a6e7d5e9703d16fa23a50d4e033acad4b3188f85e410266d068f9c`; `verify.py` = `26a8df22f1da280e77e73afc6ffa06f068a36a3db4822f3fb8b172446ae725e5`.
- Toolchains, mathlib and its prebuilt dependencies remain trusted. Direct import fingerprints and before/after checks are not a source-to-binary proof or a complete transitive dependency audit. Different platforms, build settings or paths may change binary and log hashes despite identical source bytes. Do not replace the seal to force a match. Use A and retain its authenticated evidence if the sealed objects are unavailable or incompatible.
- The checks concern the stated rank parity and functional-equation sign. They do not independently identify a minimal conductor or prove a product formula for local epsilon factors.
