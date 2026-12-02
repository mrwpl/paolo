# Fano threefolds — source release

Accepted source checkpoint: 3c0dd2c7011fa5e86371836615a7f87546caf1da
Verified snapshot: 2026-12-02T08:38:11.956633+00:00
Toolchain: leanprover/lean4:v4.35.0

Full exact-index-two five-model exhaustion with recognition, supplied invariants and separately proved nonempty loci; conventional rank-one integral Picard reduction and index bound 1–4; original-field polarized classification in indices four and three; index-one integral anticanonical generator, higher vanishing, genus g ≥ 2 with A³ = 2g − 2 and h⁰(A) = g + 2; full supplied smooth quartic invariants, stalkwise generation and an explicit Fermat example. Integral first anticanonical members, a regular section pair and a base-subscheme dimension bound are proved. The finite complete map and degree-one-or-two image theorem assume global generation. Original algebraically closed characteristic-zero fields and arbitrary Lean universes are retained.

## Build

Install Lean via elan (https://github.com/leanprover/elan), then extract source.tar.gz and enter its directory. Internet access and substantial memory/disk/time may be needed for upstream builds.

```sh
# Install elan, then enter this extracted directory.
lean --version
# Fetch the exact manifest revisions; do not run lake update.
lake build FanoThreefolds FanoThreefolds.PanelGPublicAudit FanoThreefolds.PanelGRankOneAudit FanoThreefolds.PanelEPublicAudit
```

The checked-in manifest pins every resolved Git revision. Do not regenerate it with `lake update`. The first build fetches and compiles upstream packages; no private path or private Git repository is required. Optional Mathlib cache retrieval (`lake exe cache get`) is not necessary for correctness.

The private relative Git requirement for del-pezzo is replaced only in this release configuration by path = "vendor/del-pezzo". That bundled mathematical source is the exact fc6f8e173f0f3f6286ced2a20925c947f4568540 checkpoint; its manifest and all eleven upstream revisions are unchanged. Two internal provenance comment lines are replaced without changing line numbers, theorem statements or proofs. Original and released hashes are in the manifest.

## Verification

The 2 December 2026 Panel E public library build, normal audit and separate direct Lean replay passed 8 named checks and 16 arbitrary-universe type ascriptions. Matching transitive axiom inventories cover 32 public proof theorems and 11 definitions, using only propext, Classical.choice and Quot.sound. All 244 local public/audit closure source hashes match the accepted Git checkpoint. Earlier index-two, rank-one and high-index results retain their separately dated acceptance evidence.

General anticanonical generation is not proved: the finite map and degree-one-or-two conclusions explicitly assume it. Degree one does not yet imply a proved closed immersion. Supplied quartic invariants and an explicit example do not complete the double-quadric branch, a coefficient-open family, universal genus-three recognition or deformation classification. The inter-project compiled dependency inventory retains its historical 30 November source version. No clean downloaded-source build or independent Linux comparator run is claimed.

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
