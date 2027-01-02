# Directed rational curves — source release

Accepted source checkpoint: 60470c97c96a3c65ecc5c28d48a6d97faab48000
Verified snapshot: 2027-01-02T17:00:03.207188+00:00
Toolchain: leanprover/lean4:v4.33.1

Over the original algebraically closed field, in arbitrary Lean universe: X smooth projective integral, C smooth connected projective curve, f a nonconstant K-morphism, and V a coherent saturated subsheaf of TX. The image meets the actual subbundle locus U and deg f*(reflexive det V)>0. In characteristic zero, or when V=TX in arbitrary characteristic, every closed point of f(C)∩U lies on an actual K-rational integral image curve intrinsically tangent to V. Separately, for a nonconstant complex-field morphism C→X with −K_X·f_*[C]>0, the algebra-of-jets proof constructs an actual rational integral image curve through each closed point of a nonempty open in f(C); its rationality isomorphism preserves the given complex constants.

## Build

Install Lean via elan (https://github.com/leanprover/elan), then extract source.tar.gz and enter its directory. Internet access and substantial memory/disk/time may be needed for upstream builds.

```sh
# Install elan, then enter this extracted directory.
lean --version
# Fetch the exact manifest revisions; do not run lake update.
lake build RationalCurves.DirectedBendAndBreak RationalCurves.DirectedBendAndBreakAudit RationalCurves.ProofRouteAudit RationalCurves.EveryPoint.Main RationalCurves.EveryPoint.ChainAudit RationalCurves.EveryPoint.CoverAudit RationalCurves.EveryPoint.FibreAudit RationalCurves.EveryPoint.GenericAudit RationalCurves.EveryPoint.ImageAudit RationalCurves.EveryPoint.MainAudit RationalCurves.EveryPoint.MethodAudit RationalCurves.EveryPoint.ResolutionAudit RationalCurves.EveryPoint.SpecializationAudit RationalCurves.EveryPoint.SurfaceAudit RationalCurves.EveryPoint.TargetAudit RationalCurves.JetAlgebra.GeometricEndpoint RationalCurves.JetAlgebra.ExpandedEndpointAudit RationalCurves.JetAlgebra.TorsionLocalLengthsAudit RationalCurves.JetAlgebra.MethodAudit RationalCurves.JetAlgebra.CombinedSupportAudit
```

The checked-in manifest pins every resolved Git revision. Do not regenerate it with `lake update`. The first build fetches and compiles upstream packages; no private path or private Git repository is required. Optional Mathlib cache retrieval (`lake exe cache get`) is not necessary for correctness.

The Lake configuration and manifest are unchanged from the accepted source.

## Verification

The alternative algebra-of-jets proof has 361 additive mathematical/audit modules, 96 source-matched ordinary/direct audit groups and 663 distinct standard-only named inventories. Its named endpoint, independently expanded endpoint and actual checked-body method graph passed ordinary compilation and separate direct replay. The original constants, actual integral rational image, general-image open and torsion local-length convention are checked. The current Codex author reviewed statement, manuscript method and dependencies. The earlier directed general-point and every-point evidence is retained separately.

The same Lean implementation and cached pinned imports were used. No independently implemented kernel check, clean downloaded-source build or external human peer review is claimed. The new theorem is over ℂ and asserts general closed-point incidence without tangency. Its contradiction is the graded jet-algebra, generic-nilpotence, double-filtration and convergent generating-series argument; the old bend-and-break endpoint is not called. The explicit torsion-length formula is supporting identification of the Euler-characteristic convention, not an extra endpoint premise. Substantial geometry is supplied by the pinned MiyaokaMori package, including its Stacks-derived modules; Mathlib supplies Luroth and analytic/algebraic foundations. Proof-reference graphs distinguish implementation and signature references and are not minimal dependency certificates.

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
