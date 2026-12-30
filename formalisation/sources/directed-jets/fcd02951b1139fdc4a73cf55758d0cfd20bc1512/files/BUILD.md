# Directed rational curves — source release

Accepted source checkpoint: fcd02951b1139fdc4a73cf55758d0cfd20bc1512
Verified snapshot: 2026-12-30T04:41:13.621850+00:00
Toolchain: leanprover/lean4:v4.33.1

Over the original algebraically closed field, in arbitrary Lean universe: X smooth projective integral, C smooth connected projective curve, f a nonconstant K-morphism, and V a coherent saturated subsheaf of TX. The image meets the actual subbundle locus U and deg f*(reflexive det V)>0. In characteristic zero, or when V=TX in arbitrary characteristic, every closed point of f(C)∩U lies on an actual K-rational integral image curve intrinsically tangent to V.

## Build

Install Lean via elan (https://github.com/leanprover/elan), then extract source.tar.gz and enter its directory. Internet access and substantial memory/disk/time may be needed for upstream builds.

```sh
# Install elan, then enter this extracted directory.
lean --version
# Fetch the exact manifest revisions; do not run lake update.
lake build RationalCurves.DirectedBendAndBreak RationalCurves.DirectedBendAndBreakAudit RationalCurves.ProofRouteAudit RationalCurves.EveryPoint.Main RationalCurves.EveryPoint.ChainAudit RationalCurves.EveryPoint.CoverAudit RationalCurves.EveryPoint.FibreAudit RationalCurves.EveryPoint.GenericAudit RationalCurves.EveryPoint.ImageAudit RationalCurves.EveryPoint.MainAudit RationalCurves.EveryPoint.MethodAudit RationalCurves.EveryPoint.ResolutionAudit RationalCurves.EveryPoint.SpecializationAudit RationalCurves.EveryPoint.SurfaceAudit RationalCurves.EveryPoint.TargetAudit
```

The checked-in manifest pins every resolved Git revision. Do not regenerate it with `lake update`. The first build fetches and compiles upstream packages; no private path or private Git repository is required. Optional Mathlib cache retrieval (`lake exe cache get`) is not necessary for correctness.

The Lake configuration and manifest are unchanged from the accepted source.

## Verification

The release retains the 665 earlier modules and adds 73 modules for the every-point extension, for 738 mathematical and audit modules. The earlier 117 and new 11 ordinary/direct audit pairs cover these sources; their union has 2,421 distinct standard-only transitive axiom inventories. The new theorem and independently expanded statement passed ordinary and separate direct checks on 29 December 2026 UTC. A separate AI adviser review of the statement, definitions, ten extension steps and supplying contracts completed on 30 December 2026 UTC, followed by revalidation of the saved source-matched evidence. The earlier general-point main/expanded/method fresh source replay is dated 28 December 2026 UTC. External human peer review is not claimed.

The same Lean implementation and cached pinned imports were reused. The adviser review did not run a new compiler. No artifact-cleared whole-library build, fresh downloaded-release build or independently implemented proof-kernel check is claimed. The pinned MiyaokaMori-CharZero repository supplies substantial geometry, including punctured cones, normalisation, ruled surfaces, point blowups, special-fibre cycles, intersection numbers and the component-chain argument. No upstream Miyaoka-Mori endpoint or the old general-point endpoint closes the new theorem. Reference paths may contain types inside proof values and do not give a minimal dependency set. The theorem uses the integral-variety convention and classical closed points.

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
