# Negativity Lemma — source release

Accepted source checkpoint: d4f1148f6e9c6b75cd64518b9e7478647aa4d5a9
Verified snapshot: 2026-12-01T07:23:37.502929+00:00
Toolchain: leanprover/lean4:v4.35.0

For f:Y → X projective birational over an arbitrary field, normal varieties Y,X, Q-Cartier rational Weil D, −D f-nef and effective f_*D imply effective D. Arbitrary universe and dimension. Conventional Stacks projectivity and Euler-nef version also proved.

## Build

Install Lean via elan (https://github.com/leanprover/elan), then extract source.tar.gz and enter its directory. Internet access and substantial memory/disk/time may be needed for upstream builds.

```sh
# Install elan, then enter this extracted directory.
lean --version
# Fetch the exact manifest revisions; do not run lake update.
lake build Negativity.InfrastructureAxiomAudit Negativity.DegreeSemanticZeroSchemeNegativityConventionalEuler
```

The checked-in manifest pins every resolved Git revision. Do not regenerate it with `lake update`. The first build fetches and compiles upstream packages; no private path or private Git repository is required. Optional Mathlib cache retrieval (`lake exe cache get`) is not necessary for correctness.

The Lake configuration and manifest are unchanged from the accepted source.

## Verification

Selected checks on 1 December 2026 passed the unchanged approved target and an independent full conventional Euler-nef signature. All 70 displayed declaration names and 73 standard-only axiom reports were checked. The earlier whole-library build covered 697 modules on 10 November 2026; this release selects 695 accepted modules and omits two obsolete probes.

Today’s selected audits are not a fresh whole-library rebuild. No clean downloaded-release build or independent Linux comparator has been performed; the normal/direct audits use the same Lean implementation.

This release has not passed a fresh network-isolated clean build from downloaded sources. Source hashes, local import closure, manifests and archive completeness are checked by the publication pipeline.

## Licence and attribution

Publication is authorised by the project owner. No project-wide open-source reuse licence was found or added. Existing source notices remain in place. Upstream dependencies are fetched separately at the pinned revisions and retain their own licences. Choosing a broader reuse licence remains an owner decision.

## Exact upstream pins

- Stacks: 5ed82d14634e8d9576bb844c7bd4e3da66d450e7 (https://github.com/AxiomMath/Stacks)
- mathlib: 56a005855ea17e0b0958f73ec801ae140b0a1679 (https://github.com/leanprover-community/mathlib4)
- plausible: dfa4f38190d07c37e315953e08b90fe2d95b3c24 (https://github.com/leanprover-community/plausible)
- LeanSearchClient: d6b4c7be5be75ec4917c873ac50c756dc1436372 (https://github.com/leanprover-community/LeanSearchClient)
- importGraph: a41f0e9a4dea23188ea9cc1c41ac9f8bbafe0b93 (https://github.com/leanprover-community/import-graph)
- proofwidgets: df72b022e558978a1c50264cfc4d7fec86fa8e04 (https://github.com/leanprover-community/ProofWidgets4)
- aesop: 4a174c490d8707121c4a9290800489f105d85e07 (https://github.com/leanprover-community/aesop)
- Qq: dce0ad79c486cb1fb504af04f953c3466b0c6db8 (https://github.com/leanprover-community/quote4)
- batteries: 66e469188fe07963e5cf666c7d4433f45b8131c5 (https://github.com/leanprover-community/batteries)
- Cli: c24fe6078c630e89b489bffe59b3e20ac30d12c8 (https://github.com/leanprover/lean4-cli)
