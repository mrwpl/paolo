# Directed rational curves — source release

Accepted source checkpoint: 4d861253d4504a08943dce923e70b298542e4c9f
Verified snapshot: 2026-12-28T23:38:03.414435+00:00
Toolchain: leanprover/lean4:v4.33.1

Original algebraically closed field; X smooth projective integral; C smooth connected projective curve; nonconstant K-morphism; coherent saturated V in TX, a subbundle at the generic point of the image; positive pullback reflexive determinant degree; CharZero K or V=TX; actual K-rational intrinsic directed image curve through every closed point of a nonempty open of f(C).

## Build

Install Lean via elan (https://github.com/leanprover/elan), then extract source.tar.gz and enter its directory. Internet access and substantial memory/disk/time may be needed for upstream builds.

```sh
# Install elan, then enter this extracted directory.
lean --version
# Fetch the exact manifest revisions; do not run lake update.
lake build RationalCurves.DirectedBendAndBreak RationalCurves.DirectedBendAndBreakAudit RationalCurves.ProofRouteAudit
```

The checked-in manifest pins every resolved Git revision. Do not regenerate it with `lake update`. The first build fetches and compiles upstream packages; no private path or private Git repository is required. Optional Mathlib cache retrieval (`lake exe cache get`) is not necessary for correctness.

The Lake configuration and manifest are unchanged from the accepted source.

## Verification

The 665 project modules are covered by 117 ordinary/direct audit pairs and 2,349 distinct transitive axiom inventories. All use at most propext, Classical.choice and Quot.sound. Fresh source replay of the main theorem, independently expanded endpoint and proof-route audit passed on 28 December 2026 UTC. A targeted AI adviser review on 2026-12-28 compared the statement, geometric meanings and 17-step proof route with version 13. This is not external human peer review.

The same Lean implementation and cached pinned upstream imports were reused. No artifact-cleared whole-library build, fresh downloaded-release build or independently implemented proof-kernel check is claimed. Reference paths may include types inside proof bodies and do not alone certify mathematical fidelity. The manuscript uses the integral-variety convention. The proof uses its selected relative-etale coordinate branch, with a numerical-ampleness expansion at N01.

This release has not passed a fresh network-isolated clean build from downloaded sources. Source hashes, local import closure, manifests and archive completeness are checked by the publication pipeline.

## Licence and attribution

Publication is authorised by the project owner. No project-wide open-source reuse licence was found or added. Existing source notices remain in place. Upstream dependencies are fetched separately at the pinned revisions and retain their own licences. Choosing a broader reuse licence remains an owner decision.

## Exact upstream pins

- MiyaokaMori: 19bb10861c147ef393d002cdb03489130b653880 (https://github.com/frenzymath/MiyaokaMori-CharZero)
- mathlib: 0df444a360eaa60ab8c11dca51a86af692955474 (https://github.com/leanprover-community/mathlib4)
- plausible: b7eb3304aeae834b12dda98993a37f6a41f6f0bb (https://github.com/leanprover-community/plausible)
- LeanSearchClient: 5f4d51b81cbd3f6b32b156bfad9056621a040404 (https://github.com/leanprover-community/LeanSearchClient)
- importGraph: 16f02aa7642864af59f1ff0e384a015994db9118 (https://github.com/leanprover-community/import-graph)
- proofwidgets: 4be2e3d5087eeb272cf5a8853b8f9dd025ef5957 (https://github.com/leanprover-community/ProofWidgets4)
- aesop: 3448c0bcc5ce01b2d1546e483ec3620e32df3d0e (https://github.com/leanprover-community/aesop)
- Qq: 92c15be17b7caf78c2ad767ec40f89052d908d81 (https://github.com/leanprover-community/quote4)
- batteries: 4488d40d070b9700d4d5a6aa342f0d40c31b2a2d (https://github.com/leanprover-community/batteries)
- Cli: 6130a47896ce867c6a4a55373441e59e565bad0f (https://github.com/leanprover/lean4-cli)
