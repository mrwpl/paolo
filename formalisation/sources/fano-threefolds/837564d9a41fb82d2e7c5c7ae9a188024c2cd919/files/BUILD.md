# Fano threefolds — source release

Accepted source checkpoint: 837564d9a41fb82d2e7c5c7ae9a188024c2cd919
Verified snapshot: 2026-12-07T04:20:56.462215+00:00
Toolchain: leanprover/lean4:v4.35.0

Full index-two five-model exhaustion, recognition, supplied invariants and stated nonempty loci; conventional rank-one integral Picard reduction and exact index bound 1–4; polarized index-three/four classification; index-one genus formulas. Unconditional anticanonical generation and the complete embedding-or-degree-two-map alternative are verified for every smooth projective integral Fano threefold of numerical Picard number one and exact integral index one, over its original algebraically closed characteristic-zero field at arbitrary Lean universe. The actual hyperplane pullback and complete sections are identified. The full genus-two sextic-double-solid model package, both supplied genus-three models and quartic family, and supplied genus-four/five complete intersections with nonempty smooth coefficient families are verified. Reusable linear/avoidance and regular-cut adjunction/intersection interfaces retain their precise hypotheses. Original-field marked-base and ample-polarization comparisons are audited. The anticanonical proof uses one smooth exceptional component, Kawamata–Viehweg vanishing and numerical replacement on a Stein curve. Full intrinsic genus-three recognition is verified over the original algebraically closed characteristic-zero field at arbitrary universe: the actual complete anticanonical map is a quartic embedding or a finite flat double cover of its smooth quadric image with smooth quartic branch, identified as the cyclic cover over that image.

## Build

Install Lean via elan (https://github.com/leanprover/elan), then extract source.tar.gz and enter its directory. Internet access and substantial memory/disk/time may be needed for upstream builds.

```sh
# Install elan, then enter this extracted directory.
lean --version
# Fetch the exact manifest revisions; do not run lake update.
lake build FanoThreefolds FanoThreefolds.PanelGPublicAudit FanoThreefolds.PanelGRankOneAudit FanoThreefolds.PanelEPublicAudit FanoThreefolds.PanelEQuarticFamilyAudit FanoThreefolds.PanelECardsPublicAudit FanoThreefolds.PanelEMapSupplementAudit FanoThreefolds.PanelEGenusTwoCoverAlgebraPublicAudit FanoThreefolds.PanelEGenusTwoSexticPublicAudit FanoThreefolds.PanelGLinearAdjunctionPublicAudit FanoThreefolds.PanelThreePartialsCurvePublicAudit FanoThreefolds.PanelThreePartialsPublicAudit FanoThreefolds.PanelEResidualPublicAudit FanoThreefolds.PanelEThreeBoxesPublicAudit FanoThreefolds.PanelEResidualRegularFirstPublicAudit FanoThreefolds.PanelEResidualFixedCurveAudit FanoThreefolds.PanelEPointCurveObstructionPublicAudit FanoThreefolds.PanelEResidualCentreFieldPublicAudit FanoThreefolds.PanelEResidualLocalPublicAudit FanoThreefolds.PanelEGenusFivePublicAudit FanoThreefolds.PanelEResidualDoubledCentrePublicAudit FanoThreefolds.PanelEResidualTransversePublicAudit FanoThreefolds.PanelEResidualResolvedSystemPublicAudit FanoThreefolds.PanelEPointPublicAudit FanoThreefolds.PanelEResidualMarkedPairPublicAudit FanoThreefolds.PanelEResidualCentreSectionsPublicAudit FanoThreefolds.PanelEResidualComplexGeometryPublicAudit FanoThreefolds.PanelEPointMarkedBasePublicAudit FanoThreefolds.PanelEResidualPolarizationPublicAudit FanoThreefolds.PanelEAnticanonicalPublicProofAudit FanoThreefolds.LowGenusThreePublicAudit
```

The checked-in manifest pins every resolved Git revision. Do not regenerate it with `lake update`. The first build fetches and compiles upstream packages; no private path or private Git repository is required. Optional Mathlib cache retrieval (`lake exe cache get`) is not necessary for correctness.

The private relative Git requirement for del-pezzo is replaced only in this release configuration by path = "vendor/del-pezzo". That bundled mathematical source is the exact fc6f8e173f0f3f6286ced2a20925c947f4568540 checkpoint; its manifest and all eleven upstream revisions are unchanged. Two internal provenance comment lines are replaced without changing line numbers, theorem statements or proofs. Original and released hashes are in the manifest.

## Verification

The unconditional anticanonical endpoints passed the public build, twelve independently expanded examples and separate direct Lean replay on 6 December 2026, with seventy matching transitive axiom inventories. The accompanying polarization and marked-field audits have fifty-six and twenty-nine inventories. Five additional paired suites check 185 distinct declarations and 22 expanded examples. Retained dated inventories cover 775 distinct declarations, including 630 theorems. Only propext, Classical.choice and Quot.sound occur. Publication reuses this recorded Lean evidence; its date is not a new proof-verification date. On 7 December 2026 the genus-three recognition theorem passed the selected proof build, public import, named and independently expanded arbitrary-universe ascriptions and separate direct Lean replay. The two endpoint inventories agree and use only propext, Classical.choice and Quot.sound.

The anticanonical theorem does not classify its images or prove a genus bound or deformation classification. The degree-two alternative is finite dominant surjective with function-field degree two onto the scheme-theoretic image; general flatness is not claimed. The uniform fourfold minimal-centre H1 lemma remains unverified. Normal/direct audits use the same Lean 4.35.0 implementation and import compiled proofs. Publication checks hashes, local import closure, pins, archives and links without rerunning Lean. No fresh downloaded-source build, separate Linux comparator or independently implemented proof-kernel check is claimed. Historical dependency inspections retain their own dated granularity and versions. The new genus-three recognition result identifies its two complete-map alternatives; it does not complete genus-four/five recognition or the higher-genus and deformation-classification goals.

This release has not passed a fresh network-isolated clean build from downloaded sources. Source hashes, local import closure, manifests and archive completeness are checked by the publication pipeline.

## Licence and attribution

Publication is authorised by the project owner. No project-wide open-source reuse licence was found or added. Existing source notices remain in place. Upstream dependencies are fetched separately at the pinned revisions and retain their own licences. Choosing a broader reuse licence remains an owner decision.

## Exact upstream pins

- del-pezzo: fc6f8e173f0f3f6286ced2a20925c947f4568540 (../del-pezzo)
- MMP: 1f9ade367087ec711a2ce1382bad279a5a0284c3 (https://github.com/AxiomMath/MMP)
- Stacks: c496df0d9beea9deaeabcea8492605f9a0a2313b (https://github.com/AxiomMath/Stacks)
- mathlib: 56a005855ea17e0b0958f73ec801ae140b0a1679 (https://github.com/leanprover-community/mathlib4)
- plausible: dfa4f38190d07c37e315953e08b90fe2d95b3c24 (https://github.com/leanprover-community/plausible)
- LeanSearchClient: d6b4c7be5be75ec4917c873ac50c756dc1436372 (https://github.com/leanprover-community/LeanSearchClient)
- importGraph: a41f0e9a4dea23188ea9cc1c41ac9f8bbafe0b93 (https://github.com/leanprover-community/import-graph)
- proofwidgets: df72b022e558978a1c50264cfc4d7fec86fa8e04 (https://github.com/leanprover-community/ProofWidgets4)
- aesop: 4a174c490d8707121c4a9290800489f105d85e07 (https://github.com/leanprover-community/aesop)
- Qq: dce0ad79c486cb1fb504af04f953c3466b0c6db8 (https://github.com/leanprover-community/quote4)
- batteries: 66e469188fe07963e5cf666c7d4433f45b8131c5 (https://github.com/leanprover-community/batteries)
- Cli: c24fe6078c630e89b489bffe59b3e20ac30d12c8 (https://github.com/leanprover/lean4-cli)
