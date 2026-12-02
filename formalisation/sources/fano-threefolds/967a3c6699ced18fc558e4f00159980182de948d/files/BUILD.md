# Fano threefolds — source release

Accepted source checkpoint: 967a3c6699ced18fc558e4f00159980182de948d
Verified snapshot: 2026-12-02T20:50:12.456359+00:00
Toolchain: leanprover/lean4:v4.35.0

Full index-two five-model exhaustion, recognition, supplied invariants and separately proved nonempty loci; conventional rank-one integral Picard reduction and exact index bound 1–4; polarized index-three/four classification; index-one genus and section formulas. Both supplied genus-three models (smooth quartics and smooth quartic-branched double quadrics) have full invariants and generated five-section anticanonical systems. The smooth quartic parameter open in projective 69-space, its universal family, Fermat point and polarized field fibres are verified. In genus two, the original anticanonical system is globally generated and gives a finite flat rank-two complete map to polynomial P³. Given generation in genus three, its degree-one complete map is a quartic embedding. Original algebraically closed characteristic-zero fields and arbitrary Lean universes are retained.

## Build

Install Lean via elan (https://github.com/leanprover/elan), then extract source.tar.gz and enter its directory. Internet access and substantial memory/disk/time may be needed for upstream builds.

```sh
# Install elan, then enter this extracted directory.
lean --version
# Fetch the exact manifest revisions; do not run lake update.
lake build FanoThreefolds FanoThreefolds.PanelGPublicAudit FanoThreefolds.PanelGRankOneAudit FanoThreefolds.PanelEPublicAudit FanoThreefolds.PanelEQuarticFamilyAudit FanoThreefolds.PanelECardsPublicAudit FanoThreefolds.PanelEMapSupplementAudit
```

The checked-in manifest pins every resolved Git revision. Do not regenerate it with `lake update`. The first build fetches and compiles upstream packages; no private path or private Git repository is required. Optional Mathlib cache retrieval (`lake exe cache get`) is not necessary for correctness.

The private relative Git requirement for del-pezzo is replaced only in this release configuration by path = "vendor/del-pezzo". That bundled mathematical source is the exact fc6f8e173f0f3f6286ced2a20925c947f4568540 checkpoint; its manifest and all eleven upstream revisions are unchanged. Two internal provenance comment lines are replaced without changing line numbers, theorem statements or proofs. Original and released hashes are in the manifest.

## Verification

The accepted 2 December 2026 public source e274e26 passed the supplemental public build, named and independently expanded audit and separate direct Lean replay. Across three public audits, 247 distinct declarations have matching normal/direct transitive axiom lists: 153 theorems, 56 definitions, 26 abbreviations and 12 instances. The union contains only propext, Classical.choice and Quot.sound. All 266 compiled local public/audit closure source hashes match the accepted Git checkpoint. Earlier index-two, rank-one and high-index results retain their separately dated evidence.

Genus-two generation and its finite flat degree-two complete map are unconditional under the conventional hypotheses and volume two. The general generation target is still open. The genus-three quartic embedding assumes generation and degree one; the general degree-one closed immersion is still open. No connectedness, deformation classification, clean downloaded-source build or independent Linux comparator is claimed. Historical inter-project compiled dependency inventories retain their original recorded version.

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
