# Fano threefolds — source release

Accepted source checkpoint: 5b1f4d10aeb7d66285ef8a980c5f4f3cdba1004f
Verified snapshot: 2026-12-04T07:29:10.392204+00:00
Toolchain: leanprover/lean4:v4.35.0

Full index-two five-model exhaustion, recognition, supplied invariants and stated nonempty loci; conventional rank-one integral Picard reduction and exact index bound 1–4; polarized index-three/four classification; index-one genus formulas. The full genus-two smooth-sextic recognition, supplied-model invariants and nonempty affine 84-coefficient locus are verified, as are both supplied genus-three model packages and the quartic parameter family. Two reusable Panel G interfaces are now verified: kernel dimensions/nonzero common solutions and finite relative avoidance over infinite fields; and conormal/Cartier adjunction with mixed intersection restriction and arbitrary positive-degree regular-sequence projective complete-intersection canonical twists and top hyperplane degrees, allowing singular intermediate cuts. Audited Panel E support covers canonical restriction obstructions on arbitrary regular section curves, length-two separation under the stated integral canonical-curve hypotheses, and finite-chart direction-dimension comparisons. The original fields, actual schemes/polarizations and arbitrary Lean universes are retained. Given actual stalkwise generation, the complete anticanonical map is now proved to embed or to be a finite surjective degree-two cover of its actual scheme-theoretic image. Further audited support includes original base-point jet bounds and the anticanonical-member pencil-power obstruction. Newly audited residual-surface support includes normalized adjunction, nef intersection and strict square growth, generation on the original threefold conditional on an integral residual member, and original-field integral residual Bertini under open-generation and two-dimensional-image hypotheses.

## Build

Install Lean via elan (https://github.com/leanprover/elan), then extract source.tar.gz and enter its directory. Internet access and substantial memory/disk/time may be needed for upstream builds.

```sh
# Install elan, then enter this extracted directory.
lean --version
# Fetch the exact manifest revisions; do not run lake update.
lake build FanoThreefolds FanoThreefolds.PanelGPublicAudit FanoThreefolds.PanelGRankOneAudit FanoThreefolds.PanelEPublicAudit FanoThreefolds.PanelEQuarticFamilyAudit FanoThreefolds.PanelECardsPublicAudit FanoThreefolds.PanelEMapSupplementAudit FanoThreefolds.PanelEGenusTwoCoverAlgebraPublicAudit FanoThreefolds.PanelEGenusTwoSexticPublicAudit FanoThreefolds.PanelGLinearAdjunctionPublicAudit FanoThreefolds.PanelThreePartialsCurvePublicAudit FanoThreefolds.PanelThreePartialsPublicAudit FanoThreefolds.PanelEResidualPublicAudit
```

The checked-in manifest pins every resolved Git revision. Do not regenerate it with `lake update`. The first build fetches and compiles upstream packages; no private path or private Git repository is required. Optional Mathlib cache retrieval (`lake exe cache get`) is not necessary for correctness.

The private relative Git requirement for del-pezzo is replaced only in this release configuration by path = "vendor/del-pezzo". That bundled mathematical source is the exact fc6f8e173f0f3f6286ced2a20925c947f4568540 checkpoint; its manifest and all eleven upstream revisions are unchanged. Two internal provenance comment lines are replaced without changing line numbers, theorem statements or proofs. Original and released hashes are in the manifest.

## Verification

Four completed public audit suites have matching normal/separate-direct transitive axiom inventories for 228 distinct declarations, including 181 theorems, at their recorded dates. The latest integration on 4 December 2026 checks eight residual-support theorems, eight full-type ascriptions and two separately expanded conclusions. Its normal audit, explicit public-root build and separate direct Lean invocation passed in 590.66, 71.34 and 354.37 seconds. All eight axiom inventories agree and use only propext, Classical.choice and Quot.sound. The earlier 95-declaration audit remains accepted. The complete anticanonical embedding-or-degree-two-cover alternative assumes actual stalkwise generation; unconditional generation and the full map card remain open.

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
