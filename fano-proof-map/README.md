# Fano threefolds: formalisation atlas

An interactive mathematical roadmap towards the classification of smooth complex Fano threefolds with numerical Picard number one into 17 deformation families.

The website is a dated, curated dependency graph, not an exhaustive extraction of Lean's kernel dependencies and not a live agent monitor. A node is a mathematical milestone; counting nodes does not measure the percentage of work completed.

## Files and use

- `index.html`, `styles.css`, `app.js`: the buildless, offline-capable interface.
- `graph-data.js`: statements, hypotheses, dependencies, status and evidence records.
- Open `index.html` directly, or serve this directory with `python3 -m http.server 8080`.
- Published page: https://mrwpl.github.io/paolo/fano-proof-map/

No installation, paid service, external JavaScript library or analytics service is required. Source repositories and build artifacts are not uploaded with this webpage.

## Reading the graph

Arrows point from an ingredient to the conclusion it supports. Dashed arrows denote alternative strategies. Book panels A–F organise the classification, index-two branch, two-quadric recognition, two-quadric construction, index-one branch and deformation-family obligations. Additional views expand shared foundations and the verified cubic case.

Each result's detail panel separates its mathematical statement, assumptions, status, provenance and evidence. A proved implication does not establish that its assumptions have been constructed. In particular, supplied models, intrinsic recognition and deformation-family classification are different obligations.

The algebraic theorems retain their recorded field and universe hypotheses. The ultimate deformation-classification goal is over the complex numbers. “Open” means not verified in this project snapshot; it is not a claim that nobody has formalised the result elsewhere. Names of upstream libraries alone are not verification certificates.

## Updating the snapshot

1. Read the current mathematical state and exact theorem declarations in the proof project, plus its saved build, expanded-type and axiom-audit receipts. Use those receipts rather than commit titles alone.
2. Review the corresponding book panels. Preserve the distinction between a proved conditional lemma, a compiled draft, an unchecked source candidate and an open theorem.
3. Update `graph-data.js`, its snapshot date and checkpoint. Use stable node IDs, unique IDs and valid acyclic dependencies. Do not add a planned hypothesis-construction result as a purported established dependency of an already verified conditional lemma.
4. Record the exact scope and the provenance of each result. Include all-member and special-member obligations when updating a model-classification branch.
5. Publish only public-safe summaries. Evidence paths are repository-relative references to locally retained receipts, not public downloads of the private proof repository. Do not copy account details, credentials, local absolute paths or private working logs.
6. When an asset changes, refresh its `?v=` content-hash suffix in `index.html` (`styles.css`, `graph-data.js`, and `app.js`). This prevents a newly fetched page from using a cached older script or stylesheet.
7. Check search, panel navigation, result details, prerequisite/consequence highlighting, filters and exports in a browser before publishing the updated static files.

Verification recorded here comprises saved Lean checks and axiom audits. A separate replay using Lean is not an independently implemented proof checker. The project’s Linux-only SHEAF comparator was not run for this snapshot.

## Hosting

These files live in the `fano-proof-map/` subdirectory of the existing `mrwpl/paolo` website repository. Its existing GitHub Pages workflow publishes the static repository; no change to repository visibility or to the personal website's other pages is required.

## Current weighted-sextic integration, 30 November 2026

Checkpoint `7ff5b2f0b429f4dba0aac34ca1c8932215988995` integrates the supplied weighted-sextic invariants, explicit Fermat example and actual coefficient-space parameter open into the public `FanoThreefolds` library. The snapshot timestamp is `2026-11-30T06:50:13.747333Z`. There are **129 boxes: 67 verified, 3 partial, 0 compiled/audit-pending and 59 open**. **Panel B is 27/27 verified.** Only the existing `d1-construction` and `d1-existence` nodes are promoted; node IDs, statements, hypotheses, conclusions, dependencies and panel membership are preserved. Counts describe the graph's decomposition, not mathematical effort or a completion percentage.

The exported endpoints are:

- `FanoThreefolds.PanelB.DegreeOne.suppliedWeightedSexticStatement_proved.{u}`
- `FanoThreefolds.PanelB.DegreeOne.weightedSexticExampleStatement_proved.{u}`
- `FanoThreefolds.PanelB.DegreeOne.weightedSexticParameterOpenStatement_proved.{u}`

They retain the original algebraically closed characteristic-zero field and arbitrary Lean universe. The exact supplied theorem assumes smoothness and the two nonzero axis coefficients. On the actual supplied quotient Proj it proves the canonical and anticanonical identifications, ampleness, H³=1, anticanonical cube 8, integral Picard group Z[H], numerical rank one and exact index two. Invertibility of the restricted O(1) is a conclusion.

The explicit admissible equation is `x0^6 + x1^6 + x2^6 + x3^3 + x4^2`. The parameter theorem constructs the actual universal weighted sextic and a nonempty open in its full affine coefficient scheme. It contains a ground-field coefficient witness; every residue-field fibre over the open is smooth; coefficient-point membership is equivalent to admissibility of the actual specialization; and every admissible ground-field specialization has the supplied invariant package. These are model and parameter-open theorems. They do not assert connectedness or identification with a single deformation family. General index bounds, the high-index cases and the index-one branch remain open in this snapshot.

The public build, named and independently expanded type checks, normal axiom audit and separate direct Lean replay passed. Matching transitive axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. All `213` local source hashes in the public import/audit closure match the accepted checkpoint; the eleven original pins and frozen del Pezzo supplement are preserved. The separate Linux comparator remains unrun. Public-safe evidence identifiers are `projects/fano-threefolds/audit/panel-b-weighted-sextic-verification.json` and `projects/fano-threefolds/audit/panel-b-weighted-sextic-public-closure.json`. They identify locally retained records; no private source, working logs, credentials or account data are uploaded with the map.

## Earlier index-two models and V₅ parameter open, 29 November 2026

The 29 November V₅ parameter-open integration checkpoint is `238322f`. The earlier index-two model-exhaustion verification is at `9b7d9c7`, with its public proof sources at `33ef73a`. All five intrinsic polarized recognition cases and the primitive index-two degree bound are verified. Conventional numerical Picard rank one now gives the actual ample integral Picard generator. Every exact-index-two input has degree one through five and its original-field polarized weighted-sextic, quartic-double-solid, cubic, two-quadric or Grassmannian model.

Every supplied smooth three-dimensional section of Gr(2,5) by three independent Plücker hyperplanes now has the full invariant package: canonical line H^(-2), H³=5, anticanonical cube 40, integral Picard group Z[H], numerical rank one and exact index two. Intrinsic degree-five recognition proves the whole Pfaffian image ideal, the complete seven-section embedding and the polarized native Grassmannian identification. These retain the original algebraically closed characteristic-zero field and arbitrary Lean universe.

At the earlier index-two completion checkpoint, the public library build, independent expanded types and separate direct Lean replay passed. All 21 type ascriptions and 37 matching transitive axiom reports passed, using only `propext`, `Classical.choice` and `Quot.sound`. All 199 public local source hashes match; the eleven original dependency pins and the frozen del Pezzo supplement `fc6f8e1` are preserved. The separate Linux comparator remains unrun. Public-safe record identifiers: `projects/fano-threefolds/audit/panel-b-three-boxes-completion.json` and `projects/fano-threefolds/audit/PANEL-B-NATIVE-COMPLETION.md`. These identify locally retained evidence; private sources, working logs and account data are not uploaded with the map.

At that historical checkpoint there were 129 boxes: **65 verified, 3 partial, 0 compiled/audit-pending and 61 open**. Panel B then had 27 boxes: **25 verified, 0 partial, 0 compiled and 2 open**. That update promoted the existing nonempty Grassmannian-family box. The previous update promoted degree-five recognition, degree-five supplied invariants, index-two exhaustion, the degree bound and the primitive Picard generator. Node identities and mathematical statements/conclusions are preserved. The exact-index-two hypothesis is now explicit in its aggregate detail. Counts measure the diagram's decomposition, not mathematical effort.

At that historical snapshot, Panel B's two open boxes were the supplied weighted-sextic invariants and the nonempty weighted-sextic family. The 30 November integration above closes both. The Grassmannian-section parameter-open theorem is now verified in the main library: an actual nonempty open in the full thirty-coefficient affine scheme, with membership equivalent to independence, smoothness and dimension three. Connectedness, deformation-family identification, general index bounds and the index-one branch remain open. The complete cubic-family theorem and degree-one recognition remain integrated at `7625fbd`.

## V₅ nonempty smooth parameter open

`FanoThreefolds.PanelB.degreeFiveParameterOpenStatement_proved.{u}` proves the existing `DegreeFiveParameterOpenStatement` over the original algebraically closed characteristic-zero field at arbitrary universe. The open is the complement of the proper image of the universal projective Pfaffian incidence locus. A split evaluation and the Nullstellensatz identify its coefficient points, and the verified tangent-cut criterion gives both directions of the smooth expected-dimensional characterization. The known explicit net witnesses nonemptiness. Every member has the previously verified degree-five supplied invariant package.

The result is exported by `FanoThreefolds`. The main-library public build, independent expanded-type audit and separate direct Lean replay pass. Four matching transitive axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. The source and dependency preservation checks retain the eleven original pins and frozen del Pezzo supplement. Public-safe local evidence identifiers: `projects/fano-threefolds/audit/panel-b-parameter-open-verification.json` and `projects/fano-threefolds/audit/panel-b-parameter-open-public-closure.json`. These identify retained local records; no private proof sources, runtime logs, credentials or account data are uploaded with this map. Connectedness and deformation-family identification remain open.

## Earlier coordinator checkpoints

At `dc34039`, 32 supporting declarations passed matching narrow normal and separate direct axiom audits. Two presentations of the five-point coordinate algebra split as five copies of the original field, and graded-module results lift surjectivity, kernels and injectivity through a regular linear parameter. Their applications to the actual global slice and full resolution are now part of the completed degree-five proofs.

At `a24050a`, eight remaining weighted-sextic, degree-bound/reduction/exhaustion and cubic-family propositions and all eight independent expanded-type equalities compile. These are checked theorem interfaces, not proofs of the propositions. No node is promoted on that basis. That checkpoint's 128 boxes are followed by one new verified supporting box from the later regular-pair result, giving the current 129 boxes. The later proofs of full degree-one recognition and the complete cubic family now have main-library verification at `7625fbd`; the endpoints that were then open have subsequently been closed by the later integrations recorded above.

Book links follow the rebuilt 92-page PDF: panels A–F start on printed pages 75, 76, 78, 79, 80 and 82 respectively. The degree-one and degree-five supporting propositions are on printed pages 65–66; the completed recognition, supplied weighted-sextic invariants, nonempty parameter opens and exhaustion exposition is on printed pages 67–70. The new weighted-sextic theorems start on pages 67–68, and the Grassmannian open is on page 69. The additional cubic view points to the intrinsic recognition theorem on printed page 59.

## Complete cubic family and actual section-ring restrictions, 28 November 2026

The complete accepted `FanoThreefolds.PanelB.CubicFamily.cubicParameterFamilyStatement_proved` passed protected fresh verification at 17:33:54 UTC. All 13 proof modules compiled. Fresh Target, Proof and Audit builds and separate direct Lean replay exited0, with eight matching transitive axiom lists containing only `propext`, `Classical.choice` and `Quot.sound`. The final receipt preserves 158 frozen baseline files and all eleven dependency pins. The full statement retains the original algebraically closed characteristic-zero field at arbitrary universe, the actual coefficient Proj and universal zero scheme, a nonempty full smooth parameter open, proper smooth relative dimension three, actual polarized Cartesian fibres, smoothness equivalence, the supplied-model invariant package and scalar equivalence. It does not assert connectedness or a deformation classification.

The canonical local receipt identifier is `research/fano-panel-b/cubic-full-family-2026-11-28/control/run-20261128-161227-12075/controller-result.json`. Target SHA-256 is `22caa704f2d39d3509eecf57868f452c19b275811e2337a0ca9cd6bc29003b1e`; Audit SHA-256 is `4ecc53ae408d968b1599e636ac71764819647deb8ec4b60455a44e5fca9cca0e`. These identify locally retained records; private proof sources and logs are not uploaded with the site.

The supporting `FanoThreefolds.PanelB.DegreeOne.sectionRingStatement_proved` passed protected fresh verification at 14:44:47 UTC. It gives the two actual all-degree graded restriction algebra maps and their principal kernels. All seven supporting modules and all four checks passed, with five matching standard-only axiom lists, 156 preserved files and eleven dependency pins. Its local receipt identifier is `research/fano-panel-b/api-dual-2026-11-28/lanes/section-ring/control/run-20261128-124446-51227/controller-result.json`. It does not by itself prove the five-variable sextic presentation or polarized weighted-sextic recognition.

These original isolated receipts remain part of the provenance. The later canonical main-library integration at `7625fbd` verifies both results together with the regular pair and full degree-one recognition, whose proof preserves the supporting endpoints.

## Full intrinsic degree-one recognition, 28 November 2026

The exact accepted `FanoThreefolds.PanelB.DegreeOne.intrinsicDegreeOneRecognitionStatement_proved` passed protected fresh verification at 23:22:46 UTC. Over the original algebraically closed characteristic-zero field, at arbitrary Lean universe, it retains the actual ample Picard generator H, the anticanonical isomorphism with H⊗H and H³=1. It proves h⁰(X,H)=3 and an actual original-field isomorphism, preserving the supplied polarization, to an admissible smooth sextic in weights 1,1,1,2,3. The weight-two cube and weight-three square coefficients are nonzero.

All twelve proof-source hashes match the final receipt. Fresh Target, Proof and Audit builds and separate direct Lean replay all passed. Ten matching transitive axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`; 165 baseline files and all eleven dependency pins are preserved. The named statement, its independent expansion and the earlier regular-pair and section-ring endpoints are checked together.

The canonical local receipt identifier is `research/fano-panel-b/degree-one-recognition-api-2026-11-28/control/run-20261128-222330-49175/controller-result.json`. Target SHA-256 is `05c636a58f3aad6c732c8cd1e7dce3e658b628f7d4b5401aef85bb478dbd47b8`; Proof SHA-256 is `2bd90c20940a62f42fe88892c293a6cacbce9d0a30656df96f38bf78393addbb`; Audit SHA-256 is `c09ce94c8dd6491fb2a2cb83b6c33bcdfe59e5ef7c9ce788048a2b3c538096c2`. These identify locally retained evidence; sources and private logs are not uploaded with the site.

The existing `d1-recognition` box is verified in the main library at `7625fbd`. This recognition theorem does not prove the supplied weighted-sextic invariant package, an explicit example or its nonempty parameter locus. Those obligations were open at that checkpoint; the later 30 November integration closes them as separate theorems.

## Main-library integration, 29 November 2026

Checkpoint `7625fbd4facd1038bc01efdbaa00b9bd09c15ec0` integrates the regular pair, actual section-ring restrictions, complete cubic family and full intrinsic degree-one recognition as canonical production sources. The public `FanoThreefolds` import built successfully. The dedicated combined normal build took 283.88 s and its separate direct Lean replay 218.85 s; both exited successfully. All 25 exact type ascriptions and 26 matching transitive axiom reports pass, using only `propext`, `Classical.choice` and `Quot.sound`. All 39 integrated source hashes and eleven dependency pins are preserved. The separate Linux comparator remains unrun.

The accepted evidence is [the main integration verification receipt](../../projects/fano-threefolds/audit/panel-b-api-integration-verification.json). Canonical source identities include:

| Source | SHA-256 |
| --- | --- |
| `FanoThreefolds/DegreeOneRegularPairProof.lean` | `d009aaa2a2113ef9b10ac8dcb0ea9530166259cd76d42f710192d8ab79a03323` |
| `FanoThreefolds/DegreeOneSectionRingProof.lean` | `a7643ac408d8fb0f08292c59cbef8d3d45efee82b5b8bcf33f5c47246cd1aba8` |
| `FanoThreefolds/CubicFamilyProof.lean` | `a2175ee25644f10faa6d7ef69470a0351102910a24490ecd861b52c397a9693e` |
| `FanoThreefolds/DegreeOneRecognition.lean` | `e878e2a849db83e108e2fec2121744664b0a93c9683dc241ed7eb625c9c0cfbf` |
| `FanoThreefolds/PanelBIntegrationAudit.lean` | `401ba903bbcf83865c3b05ea6d9465f152e16f11846c1fafe415c7cfa91cf64a` |

The two public exports are `FanoThreefolds.DegreeOneRecognition` and `FanoThreefolds.CubicFamilyProof`. This historical integration accepts its four milestones under their original hypotheses. The later 29 November checkpoint verifies degree-five recognition, supplied degree-five invariants, the degree bound and exhaustion; the later V₅ parameter-open integration also closes the Grassmannian-family target. The supplied weighted-sextic invariants and nonempty weighted-sextic parameter locus were open at that historical checkpoint and are closed by the 30 November integration above.
