# Fano threefolds — source release

Accepted source checkpoint: 78f26c0d4c13017fb4c33d8e43f1a41142f9c04a
Verified snapshot: 2026-12-05T19:57:49.439006+00:00
Toolchain: leanprover/lean4:v4.35.0

Full index-two five-model exhaustion, recognition, supplied invariants and stated nonempty loci; conventional rank-one integral Picard reduction and exact index bound 1–4; polarized index-three/four classification; index-one genus formulas. The full genus-two smooth-sextic recognition, supplied-model invariants and nonempty affine 84-coefficient locus are verified, as are both supplied genus-three model packages and the quartic parameter family. Two reusable Panel G interfaces are now verified: kernel dimensions/nonzero common solutions and finite relative avoidance over infinite fields; and conormal/Cartier adjunction with mixed intersection restriction and arbitrary positive-degree regular-sequence projective complete-intersection canonical twists and top hyperplane degrees, allowing singular intermediate cuts. Audited Panel E support covers canonical restriction obstructions on arbitrary regular section curves, length-two separation under the stated integral canonical-curve hypotheses, and finite-chart direction-dimension comparisons. The original fields, actual schemes/polarizations and arbitrary Lean universes are retained. Given actual stalkwise generation, the complete anticanonical map is now proved to embed or to be a finite surjective degree-two cover of its actual scheme-theoretic image. Further audited support includes original base-point jet bounds and the anticanonical-member pencil-power obstruction. Newly audited residual-surface support includes normalized adjunction, nef intersection and strict square growth, generation on the original threefold conditional on an integral residual member, and original-field integral residual Bertini under open-generation and two-dimensional-image hypotheses. The supplied smooth genus-four (2,3) complete-intersection model now has its full anticanonical, degree, complete-section and integral Picard/index package, allowing a singular containing quadric. An actual nonempty smooth model locus in affine 77-dimensional ordered coefficient space, a proper smooth relative threefold family and field-extension fibre/polarization comparisons are verified. One regular original anticanonical member now suffices for stalkwise generation; failed generation is reduced to a fixed integral curve or a closed point where every section vanishes to second order. The supplied smooth genus-five intersection of three quadrics in polynomial P6 has A=H, H^3=8, seven complete linear sections, integral Picard group Z[H] and exact index one. A nonempty smooth proper relative threefold family on an open of ordered affine 84-coefficient space, an explicit diagonal example and polarized field-extension fibres are verified. Further public anticanonical support identifies the non-two-generated base locus and its doubled degree-one curve alternative, and verifies auxiliary marked-model and log-canonical threshold comparisons under their stated hypotheses.

## Build

Install Lean via elan (https://github.com/leanprover/elan), then extract source.tar.gz and enter its directory. Internet access and substantial memory/disk/time may be needed for upstream builds.

```sh
# Install elan, then enter this extracted directory.
lean --version
# Fetch the exact manifest revisions; do not run lake update.
lake build FanoThreefolds FanoThreefolds.PanelGPublicAudit FanoThreefolds.PanelGRankOneAudit FanoThreefolds.PanelEPublicAudit FanoThreefolds.PanelEQuarticFamilyAudit FanoThreefolds.PanelECardsPublicAudit FanoThreefolds.PanelEMapSupplementAudit FanoThreefolds.PanelEGenusTwoCoverAlgebraPublicAudit FanoThreefolds.PanelEGenusTwoSexticPublicAudit FanoThreefolds.PanelGLinearAdjunctionPublicAudit FanoThreefolds.PanelThreePartialsCurvePublicAudit FanoThreefolds.PanelThreePartialsPublicAudit FanoThreefolds.PanelEResidualPublicAudit FanoThreefolds.PanelEThreeBoxesPublicAudit FanoThreefolds.PanelEResidualRegularFirstPublicAudit FanoThreefolds.PanelEResidualFixedCurveAudit FanoThreefolds.PanelEPointCurveObstructionPublicAudit FanoThreefolds.PanelEResidualCentreFieldPublicAudit FanoThreefolds.PanelEResidualLocalPublicAudit FanoThreefolds.PanelEGenusFivePublicAudit FanoThreefolds.PanelEResidualDoubledCentrePublicAudit FanoThreefolds.PanelEResidualTransversePublicAudit FanoThreefolds.PanelEResidualResolvedSystemPublicAudit FanoThreefolds.PanelEPointPublicAudit FanoThreefolds.PanelEResidualMarkedPairPublicAudit
```

The checked-in manifest pins every resolved Git revision. Do not regenerate it with `lake update`. The first build fetches and compiles upstream packages; no private path or private Git repository is required. Optional Mathlib cache retrieval (`lake exe cache get`) is not necessary for correctness.

The private relative Git requirement for del-pezzo is replaced only in this release configuration by path = "vendor/del-pezzo". That bundled mathematical source is the exact fc6f8e173f0f3f6286ced2a20925c947f4568540 checkpoint; its manifest and all eleven upstream revisions are unchanged. Two internal provenance comment lines are replaced without changing line numbers, theorem statements or proofs. Original and released hashes are in the manifest.

## Verification

The retained public audit inventories now cover 617 distinct declarations, including 503 theorems, at their recorded dates. Nine additional public normal/separate-direct suites on 5 December 2026 check 304 distinct declarations and 53 independent expanded examples. The genus-five model/family suite has 96 inventories and six examples; both endpoints are public. The anticanonical supporting suites retain their exact hypotheses. All reported transitive axiom sets are subsets of propext, Classical.choice and Quot.sound. Unconditional generation and the complete map endpoint remain open. Publication reuses recorded Lean evidence.

The full anticanonical-map box stays partial. Kernel/avoidance and regular-cut interface theorems retain their precise dimension, properness, smoothness and regularity hypotheses; later geometric applications must discharge them. Source publication checks hashes, closure, pins, archives and links without rerunning Lean. Normal and direct audits use the same Lean 4.35.0 implementation and import compiled proofs; they do not rebuild every imported proof. No fresh downloaded-release installation, separate sandboxed comparator or independently implemented proof-kernel check is claimed. Historical inter-project dependency inventories retain their recorded versions.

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
