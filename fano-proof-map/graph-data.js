/* Curated mathematical support, not literal kernel dependency edges. */
window.FANO_GRAPH = {
  "meta": {
    "title": "The rank-one Fano proof map",
    "scope": "A curated mathematical roadmap toward the 17 deformation families of smooth complex Fano threefolds with numerical Picard number one.",
    "snapshot": "2026-12-21T14:27:52.839669+00:00 · accepted source snapshot",
    "checkpoint": "04ad7cdcb44f9915b142aae6405794033a0393fc",
    "updatedAt": "2026-12-21T14:27:52.839669+00:00",
    "fieldScope": "Final classification over ℂ. Many verified local algebraic theorems hold over algebraically closed fields of characteristic zero at arbitrary Lean universe u; the regular-pair cancellation and chart theorem hold over any field.",
    "versionPins": {
      "Lean": "v4.35.0",
      "Mathlib": "56a005855ea17e0b0958f73ec801ae140b0a1679",
      "AxiomMath/Stacks": "c496df0d9beea9deaeabcea8492605f9a0a2313b",
      "MMP": "1f9ade367087ec711a2ce1382bad279a5a0284c3"
    },
    "limitations": [
      "Current snapshot: intrinsic deformation-family certificates are accepted at 04ad7cd. The final public quotient/cardinality theorem is the sole remaining required endpoint; three general route cards are optional. Other evidence retains its dated scope.",
      "Historical dated evidence below retains its original endpoint scope. Current acceptance is stated above.",
      "This is a curated mathematical dependency and planning graph, not an exhaustive kernel-extracted graph of every Lean constant.",
      "A solid arrow means selected mathematical support → result. It is not a claim that the current Lean file imports exactly that declaration. Dashed arrows describe alternative proof routes.",
      "Verified status applies only to the stated hypotheses and recorded local evidence. It does not mean every imported definition has received a separate semantic audit.",
      "A planned or partial node means the matching endpoint is not yet verified in this project; it does not mean nobody elsewhere has formalised it.",
      "The imported code is attributed to its pinned library or repository; individual authorship is not guessed.",
      "Public build and separate direct replay use the same Lean implementation. The separate Linux SHEAF comparator remains unrun.",
      "The all-dimensional Negativity Lemma and completed del Pezzo classification are valuable earlier projects but are not asserted as essential dependencies of every rank-one model theorem.",
      "The graph does not measure completion by counting boxes. Nodes have very different proof costs.",
      "This is a snapshot, not live monitoring. “In progress” labels an open assigned workstream; no claim is made that a compiler or agent is currently running.",
      "Exactly seventeen counts deformation families, not individual varieties up to isomorphism. The higher-Picard-number branches of the 105-family classification are outside this graph.",
      "The degree-four example theorem proves a nonempty smooth regular intersection over each allowed field; it does not establish a connected parameter family or one deformation class.",
      "The degree-two campaign is accepted at 8d05105: intrinsic quartic recognition, full supplied-cover invariants and the invariant-bearing Fermat example are verified. The closing public normal build and separate direct replay agree on 26 transitive axiom reports using only the standard three axioms. These model and example theorems do not prove a connected parameter family or deformation classification.",
      "Degree-five recognition and supplied-model invariants are publicly verified at source checkpoint 33ef73a and closing checkpoint 9b7d9c7. The full homogeneous image ideal, polarized native Grassmannian comparison, canonical bundle, both cubes, integral Picard group, numerical rank one and exact index two are covered. The actual nonempty coefficient-space open is now proved and integrated in the later V₅-family checkpoint; connectedness and deformation-family identification remain separate.",
      "The degree-one integral-member theorem is publicly verified at be523c2. The later integral genus-one regular-pair theorem is now integrated and publicly verified in the main library at 7625fbd. Neither supporting theorem alone supplies a weighted-sextic model; full intrinsic recognition is recorded separately.",
      "Three supporting-result boxes now display the degree-five complete embedding, degree-one integral members and degree-one regular pair. The classification targets retain their earlier statements; the larger box count records a more detailed decomposition, not a completion percentage or increase in scope.",
      "The earlier dc34039 audit covered 32 supporting declarations for five-point algebras and regular-parameter lifting. Their application to the actual global slice and full degree-five resolution is now part of the verified recognition and construction proofs.",
      "The a24050a checkpoint elaborated eight proposed endpoints. Later proofs now establish intrinsic weighted-sextic recognition, the complete cubic family, the integral-generator reduction, the primitive degree bound and five-model exhaustion. The supplied weighted-sextic invariants, explicit example and parameter open are now verified at the recorded project checkpoint; deformation-family identification remains separate.",
      "The isolated regular-pair verification had fresh Target, Proof and Audit builds and a separate direct Lean replay, five matching standard-only axiom reports, 152 preserved files and eleven pins. Its subsequent canonical main-library integration is accepted at 7625fbd under the combined production audit.",
      "The complete nonempty smooth cubic-family theorem was first verified in an isolated checkout at 17:33 UTC, with eight matching standard-only axiom reports, 158 preserved files and eleven pins. It is now integrated and publicly verified in the main library at 7625fbd. This proves the recorded parameter-family statement, not connectedness or deformation classification.",
      "The actual degree-one section-ring restriction theorem was first verified at 14:44 UTC, followed by full intrinsic weighted-sextic recognition at 23:22 UTC on 28 November. Both are now integrated and publicly verified in the main library at 7625fbd. Recognition retains the original field, arbitrary universe, Picard-generator premise and actual polarization.",
      "Full degree-one intrinsic recognition passed protected fresh Target, Proof and Audit builds and a separate direct Lean replay, with ten matching standard-only axiom reports, twelve matching proof-source hashes, 165 preserved baseline files and eleven dependency pins. The separate supplied weighted-sextic invariant package and explicit-example/parameter-locus obligations are now verified at the recorded project checkpoint. These results do not assert connectedness or deformation-family identification.",
      "At main-library checkpoint 7625fbd, the regular pair, actual section-ring restrictions, complete cubic family and full degree-one recognition are integrated as canonical sources. The public import build and the combined normal/separate-direct production audit passed; 25 exact type ascriptions and 26 matching standard-only axiom reports are recorded, with all 39 integrated source hashes and eleven dependency pins preserved. The separate Linux comparator remains unrun.",
      "The 29 November index-two completion has a successful public library build, 21 independent arbitrary-universe type ascriptions and separate direct Lean replay; all 37 audited theorem axiom lists match and use only the standard three. The public import closure has 199 matching local source hashes. Eleven original dependency pins and the frozen del Pezzo supplement at fc6f8e1 are preserved. This proves model exhaustion, not connectedness or deformation-family classification.",
      "The V₅ parameter-open theorem is integrated under its existing original-field, arbitrary-universe statement. The public library build, named and independently expanded types, normal axiom audit and separate direct Lean replay passed. Four transitive axiom reports match and use only propext, Classical.choice and Quot.sound. All 201 source hashes in the new public import/audit closure match Git. The eleven original pins and frozen del Pezzo supplement are preserved. This gives a nonempty parameter open, not connectedness or a deformation classification.",
      "At the recorded project checkpoint, the public FanoThreefolds import exports the supplied weighted-sextic invariant package, explicit Fermat example and actual nonempty coefficient-space open over the original algebraically closed characteristic-zero field at arbitrary universe. The public build, named and independently expanded type checks, normal axiom audit and separate direct Lean replay passed. Transitive axiom reports match and use only propext, Classical.choice and Quot.sound. All 213 local source hashes in the public import/audit closure match the accepted checkpoint. The eleven original dependency pins and frozen del Pezzo supplement are preserved. At that checkpoint the graph had 129 nodes: 67 verified, 3 partial and 59 open; all 27 Panel B nodes are verified. This completes the recorded index-two model boxes, not connectedness or deformation-family classification.",
      "At the recorded project checkpoint, the public FanoThreefolds import exports three Panel G packages: the rank-one primitive and conventional exact-index bound, polarized recognition and actual supplied invariants/existence for polynomial projective three-space, and polarized recognition and actual supplied invariants/existence for smooth quadratic hypersurfaces in polynomial projective four-space. All statements retain the original algebraically closed characteristic-zero field and arbitrary Lean universe u. The public build and combined named/expanded audit with separate direct Lean replay record 22 type ascriptions and three matching standard-only axiom reports. Of the 23 accepted source files, 22 are integrated byte-for-byte; the quadric recognition file has only a local tensor-category helper declaration renamed to avoid an import-name collision. Its type, body, local scope, theorem bodies, Targets and Audits are unchanged, and the original isolated campaign is preserved. The individual packages were accepted on 30 November; the conventional-input aggregates were accepted on 2 December. The index-one branch and deformation-family identification remain separate; no additional deformation-family certificate follows from the three packages.",
      "The public map links accepted source declarations and a versioned source release. Detailed audit records, internal locations and working records remain private.",
      "On 2 December 2026 the conventional-input rank-one reduction and combined exact-index-three/four polarized model theorem passed the public build and a separate Lean replay, with 11 arbitrary-universe type ascriptions and five matching standard-only axiom lists. The primitive ample generator is an output. These two assembly results do not supply the ten index-one models or deformation-family certificates.",
      "The earlier 2 December Panel E handback proves genus numerics, supplied quartic invariants and an explicit example, integral first members, regular cuts and a base-subscheme dimension bound. The finite degree-one-or-two map theorem assumes global generation. General generation, the degree-one immersion, double quadrics, the genus-three coefficient open and genus bounds remain open. The public build and direct replay agree on 43 standard-only axiom inventories, with 16 type ascriptions and 244 local closure hashes. This is historical evidence; the unconditional anticanonical theorem and intervening model results are recorded in the current snapshot.",
      "The earlier 2 December three-card handback verifies both supplied genus-three invariant packages and the nonempty smooth quartic coefficient open, plus unconditional genus-two original-stalk generation and its finite flat rank-two complete map to polynomial P³. General generation, the general degree-one embedding, sextic-branch genus-two recognition, genus bounds and deformation classification remain open. Across three public audits, 247 distinct declarations including 153 theorems have matching standard-only normal/direct axiom lists; all 266 local public/audit closure hashes match the accepted checkpoint. This is historical evidence; the unconditional anticanonical theorem and intervening model results are recorded in the current snapshot.",
      "The 3 December genus-two delivery verifies nonzero sextic multiplication, smooth branch and original-field polarized recognition; all supplied smooth sextic-double-solid invariants; and a nonempty affine 84-coefficient open with Fermat point and actual branch-fibre comparisons. Public build, six named/expanded type checks and separate direct audit have 98 matching standard-only axiom lists. General generation, other intrinsic model branches and deformation equivalence remain open. This is historical evidence; the unconditional anticanonical theorem and intervening model results are recorded in the current snapshot.",
      "The unconditional anticanonical theorem is verified at df9946e. Five new paired suites check 185 distinct declarations and 22 expanded examples; retained dated inventories cover 775 declarations. Uniform fourfold H1 vanishing is not claimed; genus bounds, remaining intrinsic recognition and deformation classification remain open.",
      "Intrinsic genus-three quartic-or-double-quadric recognition is verified at 837564d. Remaining intrinsic recognition claims concern higher genera; the full deformation classification remains open.",
      "Intrinsic genus-four complete quadric-cubic recognition is verified at aa67afb, allowing singular containing quadrics. Higher-genus recognition, genus bounds and the full deformation classification remain open.",
      "Intrinsic genus-five complete three-quadric recognition is verified at e3c5ec3. All three recognition goals in genera three, four and five have passed their public and independent direct checks. Genus bounds, higher-genus recognition and the full deformation classification remain open.",
      "Smooth polarized K3 sections are verified at 9418efe. Extra K3 Picard and Brill–Noether conditions and the Mukai-bundle route remain open.",
      "Low-genus actual graded-ring presentations are verified at 917b89b. General Fano structure-sheaf vanishing is now verified without Picard-rank or index assumptions; genus bounds, higher-genus recognition and deformation certificates remain separate.",
      "The general Fano vanishing endpoint passed public-root and independently expanded checks at 7e1ccac; no fresh downloaded-source build or separately implemented kernel check is claimed."
    ],
    "mainCheckpoint": "04ad7cdcb44f9915b142aae6405794033a0393fc",
    "bookPdfPages": 172,
    "bookPdfSha256": "f6187df7512ca5ee5432b832bc6438e941c94dbbf04fde71e1baa369054b8300",
    "workstreamUpdatedAt": "2026-12-21T14:47:01.380680+00:00"
  },
  "panels": [
    {
      "id": "A",
      "title": "Whole rank-one classification",
      "bookPage": "154",
      "description": "Overview: every arrow runs from a supporting result toward the result it helps prove. The final goal is exactly 17 deformation families."
    },
    {
      "id": "B",
      "title": "The five index-two models",
      "bookPage": "155",
      "description": "All 27 index-two boxes are verified: the five intrinsic recognition cases, primitive degree bound, integral Picard reduction, supplied-model invariants in degrees one through five, and the recorded existence results. The weighted-sextic and Grassmannian-section coefficient opens are actual nonempty parameter loci. Supplied-branch connectedness is separately accepted in Panel F; exhaustive deformation-family certificates still require assembly."
    },
    {
      "id": "C",
      "title": "Degree four: intrinsic recognition",
      "bookPage": "157",
      "description": "Completed intrinsic degree-four route: remove fixed divisors, use actual regular curves and length-two tests, embed by the complete system, and identify the full two-quadric image ideal."
    },
    {
      "id": "D",
      "title": "Degree four: supplied construction",
      "bookPage": "158",
      "description": "Completed supplied-model route: actual Cartier cuts, geometry, adjunction, numerical and Picard invariants; an explicit smooth nonempty model exists. The first quadric may be singular. Supplied-branch comparison is separately accepted; the exhaustive classification certificate remains open."
    },
    {
      "id": "E",
      "title": "The ten index-one genera",
      "bookPage": "159",
      "description": "All ten index-one recognition cases and the exhaustive original-field index-one theorem are accepted, with both genus-three and ordinary/special genus-six alternatives. The combined rank-one exhaustion across indices one through four is now accepted as well. Deformation-family certificates and final classification remain open; general Mukai-bundle and projection routes are optional."
    },
    {
      "id": "F",
      "title": "Existence, exhaustion and deformation classes",
      "bookPage": "161",
      "description": "The actual deformation relation, numerical invariance, distinct labels, supplied existence/connectedness, exhaustive intrinsic model coverage and intrinsic family certificates are accepted. Every key is inhabited and exactly one geometric deformation class, and every intrinsic input has a unique actual key. The final explicit quotient/cardinality theorem remains the sole required assembly endpoint."
    },
    {
      "id": "G",
      "title": "Shared inputs and high-index cases",
      "bookPage": "75",
      "description": "The twelve-component shared geometric interface, rank-one reduction and high-index model packages are verified under their precise separate hypotheses. The interface includes vanishing, Euler/intersection comparison, numerical degree, regular cuts, adjunction, Picard comparison, linear avoidance and complete-system results. The separate accepted high-genus recognition theorems use their own precise geometric inputs."
    },
    {
      "id": "H",
      "title": "The completed cubic proof",
      "bookPage": "56",
      "description": "Recognition and supplied-model invariants, with the main mathematical proof ingredients. Reduced Bertini pairs are proved after generation, avoiding a circular argument."
    }
  ],
  "nodes": [
    {
      "id": "shared",
      "title": "Reusable geometric interfaces",
      "statement": "Scoped vanishing, intersections, adjunction, Picard and linear-system results support the model branches.",
      "hypotheses": [
        "Each reused theorem must be matched to its precise field, dimension, smoothness and positivity hypotheses."
      ],
      "conclusion": "Scoped vanishing, intersections, adjunction, Picard and linear-system results support the model branches.",
      "status": "verified",
      "origin": "mixed",
      "panels": [
        "A",
        "G"
      ],
      "family": "shared",
      "details": "The twelve-component shared geometric interface is now publicly proved, with each component independently quantified over its original field, dimensions and universes: Euler polynomial/intersection coefficient, negative-ample cohomology, genus-one length-two separation, bijective numerical curve-degree coordinate, regular cuts, Cartier canonical adjunction, threefold complete intersections, Fano structure-sheaf vanishing, Picard comparison, linear avoidance, complete-system immersion and the anticanonical map alternative. This assembles scoped accepted results and adds no high-genus recognition or new Mukai, K3 Picard-rank or Brill–Noether hypothesis.",
      "leanDeclarations": [
        "FanoThreefolds.PanelG.SharedGeometry.sharedGeometryStatement_proved",
        "FanoThreefolds.PanelG.SharedGeometry.sharedGeometry_public_expanded"
      ],
      "evidence": [
        {
          "kind": "verification",
          "label": "Accepted at 8d5708e on 17 December 2026. The shared geometric interface passed 5 source-matched ordinary task-module builds, the public-library build, named and independently expanded public statements with five independent universes, and a separate direct Lean audit on 17 December 2026. The matching public axiom inventories are exactly propext, Classical.choice and Quot.sound. All twelve dependency pins and 150 pre-existing worktree entries were preserved. Cached pinned upstream proofs were reused; this is not a fresh downloaded-release build or a check by an independently implemented kernel."
        },
        {
          "label": "Iskovskikh–Prokhorov, Fano Varieties (1999)",
          "url": "https://link.springer.com/book/9783540614685",
          "kind": "literature"
        }
      ],
      "caveats": [
        "Each component retains its own precise field, dimension, smoothness, positivity and rank hypotheses; the package adds no common stronger premise.",
        "This is the scoped common interface listed here. It does not assert that every future geometric tool for all seventeen families has been formalised.",
        "Higher-genus intrinsic recognition, Mukai bundles, K3 Picard rank and Brill–Noether conditions remain separate obligations."
      ],
      "dependencies": [
        "euler-polynomial",
        "ample-negative",
        "curve-separation",
        "picard-numerical",
        "fano-vanishing",
        "picard-torsion",
        "anticanonical-map"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "rank-reduction",
      "title": "Rank-one → primitive index data",
      "statement": "Every smooth projective integral Fano threefold over an algebraically closed characteristic-zero field with numerical Picard number one has an actual ample integral generator H of Pic(X) and −K_X ≅ H^r, with exact index 1 ≤ r ≤ 4.",
      "hypotheses": [
        "X is a smooth projective integral threefold over an algebraically closed field k of characteristic zero.",
        "Statements are intended at arbitrary Lean universe u unless this node explicitly restricts to ℂ.",
        "The conventional numerical Picard number ρ(X) is one.",
        "X is Fano: its actual anticanonical invertible sheaf ω_X⁻¹ is ample."
      ],
      "conclusion": "The same output H and r give Pic(X)=ℤ[H], ampleness, an actual anticanonical tensor-power isomorphism and the greatest positive Picard-divisibility exponent, between one and four.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "A",
        "G"
      ],
      "family": "shared",
      "details": "The exported conventional-input theorem constructs the invertible sheaf H and the integer r; neither is an extra hypothesis. Smoothness and dimension three supply invertibility of the actual anticanonical sheaf. The integral-generator theorem and general index bound identify the positive exponent with the greatest positive divisor of the anticanonical Picard class. The original field and arbitrary universe are preserved.",
      "leanDeclarations": [
        "FanoThreefolds.PanelG.rankOneReductionStatement_proved"
      ],
      "evidence": [
        {
          "label": "Accepted 2 December 2026: public build, independent expanded types and separate direct Lean replay; matching standard-only axiom lists. The linked immutable source gives the exact statement and proof.",
          "kind": "verification summary"
        }
      ],
      "caveats": [
        "The bound is for numerical Picard number one. This theorem does not assert an arbitrary-Picard-number index bound or classify index-one genera."
      ],
      "dependencies": [
        "picard-generator",
        "index-bound"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "high-index",
      "title": "Indices 4 and 3",
      "statement": "Every rank-one Fano of index four is ℙ³; every one of index three is a smooth quadric Q³. Both constructions have the claimed invariants.",
      "hypotheses": [
        "X is a smooth projective integral threefold over an algebraically closed field k of characteristic zero.",
        "Statements are intended at arbitrary Lean universe u unless this node explicitly restricts to ℂ.",
        "The conventional numerical Picard number ρ(X) is one.",
        "X is Fano: its actual anticanonical invertible sheaf ω_X⁻¹ is ample."
      ],
      "conclusion": "Every rank-one Fano of index four is ℙ³; every one of index three is a smooth quadric Q³. Both constructions have the claimed invariants.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "A"
      ],
      "family": "shared",
      "details": "From conventional smooth Fano and numerical-rank-one inputs, the exact anticanonical divisibility index equal to four or three produces an actual ample integral Picard generator and a polarized isomorphism over the original field. Index four gives polynomial projective three-space. Index three gives the smooth zero scheme of a nonzero homogeneous quadratic form in polynomial projective four-space. The package also includes supplied-model invariants and existence for both models; no primitive generator is assumed as an additional input.",
      "leanDeclarations": [
        "FanoThreefolds.PanelG.rankOneHighIndexRecognitionStatement_proved",
        "FanoThreefolds.PanelG.rankOneHighIndexPackage_proved"
      ],
      "evidence": [
        {
          "label": "Accepted 2 December 2026: public build, 11 named/expanded arbitrary-universe type ascriptions and five matching normal/direct transitive axiom lists using only the standard three axioms.",
          "kind": "verification summary"
        }
      ],
      "caveats": [
        "The generator and polarized model are obtained on the original supplied scheme over its original field. Deformation-family identification remains a separate claim."
      ],
      "dependencies": [
        "rank-reduction",
        "p3-recognition",
        "quadric-recognition",
        "p3-construction",
        "quadric-construction"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "index-two",
      "title": "All five index-two cases",
      "statement": "Every exact-index-two, rank-one Fano belongs to one of the five model branches d=H³∈{1,2,3,4,5}.",
      "hypotheses": [
        "X is a smooth projective integral threefold over an algebraically closed field k of characteristic zero.",
        "Statements are intended at arbitrary Lean universe u unless this node explicitly restricts to ℂ.",
        "The conventional numerical Picard number ρ(X) is one.",
        "X is Fano: its actual anticanonical invertible sheaf ω_X⁻¹ is ample.",
        "The Fano index is exactly two, measured by greatest positive integral anticanonical divisibility."
      ],
      "conclusion": "Every exact-index-two, rank-one Fano belongs to one of the five model branches d=H³∈{1,2,3,4,5}.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "A",
        "B"
      ],
      "family": "index2",
      "details": "Verified over the original algebraically closed characteristic-zero field at arbitrary universe. Conventional numerical Picard rank one and exact index two give an actual ample integral Picard generator H, anticanonical line H tensor H, 1 ≤ H³ ≤ 5, and the corresponding original-field polarized weighted-sextic, quartic-double-solid, cubic, two-quadric or Grassmannian model. The two formerly explicit theorem premises of the assembly are now proved. Public source 33ef73a and closing checkpoint 9b7d9c7 have 21 type ascriptions and 37 matching standard-only axiom reports in normal and separate direct checks. This is exhaustion by geometric models; supplied weighted-sextic invariants and family certificates are separate.",
      "leanDeclarations": [
        "FanoThreefolds.PanelB.DegreeBound.rankOneIndexTwoModelStatement_proved"
      ],
      "evidence": [
        {
          "label": "Project source and documentation records retained locally.",
          "kind": "source"
        },
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        },
        {
          "label": "Iskovskikh–Prokhorov, Fano Varieties (1999)",
          "url": "https://link.springer.com/book/9783540614685",
          "kind": "literature"
        }
      ],
      "caveats": [
        "The theorem retains its stated field, universe, scheme and polarization hypotheses.",
        "Model recognition and supplied-model invariants do not establish a nonempty parameter open, connectedness or a single deformation class."
      ],
      "dependencies": [
        "degree-bound",
        "d1-recognition",
        "d2-recognition",
        "cubic-recognition",
        "quadrics-recognition",
        "d5-recognition",
        "shared"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "index-one",
      "title": "All ten index-one cases",
      "statement": "Every intrinsic rank-one exact-index-one Fano threefold has one of the ten allowed genera and its corresponding full anticanonical presentation.",
      "hypotheses": [
        "X is smooth projective integral of dimension three over its original algebraically closed characteristic-zero field, at arbitrary Lean universe.",
        "The actual anticanonical line is ample and the numerical Picard number is one.",
        "The greatest positive integral divisibility index of the actual anticanonical class in Pic(X) is exactly one."
      ],
      "conclusion": "Every smooth projective integral Fano threefold of numerical Picard number one and exact positive integral index one, over its original algebraically closed characteristic-zero field at arbitrary Lean universe, has genus g in {2,3,4,5,6,7,8,9,10,12} and the corresponding actual anticanonical presentation. The anticanonical class generates the actual integral Picard group, its cube is 2g−2 and h0 is g+2. The exhaustive theorem retains both genus-three alternatives, ordinary and special genus-six presentations and the varying genus-twelve alternating net, with each accepted branch’s full scheme and section comparisons. No supplied-model, auxiliary-bundle, K3 Picard-rank, Brill–Noether or general-member hypothesis is added.",
      "status": "verified",
      "origin": "accepted original-field Lean theorem",
      "panels": [
        "A",
        "E"
      ],
      "family": "index1",
      "details": "Every smooth projective integral Fano threefold of numerical Picard number one and exact positive integral index one, over its original algebraically closed characteristic-zero field at arbitrary Lean universe, has genus g in {2,3,4,5,6,7,8,9,10,12} and the corresponding actual anticanonical presentation. The anticanonical class generates the actual integral Picard group, its cube is 2g−2 and h0 is g+2. The exhaustive theorem retains both genus-three alternatives, ordinary and special genus-six presentations and the varying genus-twelve alternating net, with each accepted branch’s full scheme and section comparisons. No supplied-model, auxiliary-bundle, K3 Picard-rank, Brill–Noether or general-member hypothesis is added.",
      "leanDeclarations": [
        "FanoThreefolds.PanelE.IndexOneRecognition.indexOneRecognitionStatement_proved",
        "FanoThreefolds.PanelE.IndexOneRecognition.indexOneRecognition_public_expanded"
      ],
      "evidence": [
        {
          "kind": "verification",
          "label": "The combined index-one theorem is accepted at eed3bd7 on 21 December 2026. All 13 selected checks passed: five staged contract/proof checks, five ordinary module builds and three final public-root, expanded public-audit and separate direct Lean checks. Independent review matched six accepted source hashes, twelve saved objects/traces, all thirteen successful receipts and log hashes, twelve dependency pins and 150 protected pre-existing worktree files. Named and independently expanded endpoint inventories contain exactly propext, Classical.choice and Quot.sound. These checks use the same Lean implementation and pinned cached upstream proofs; no fresh downloaded-release build or independent proof kernel is claimed."
        },
        {
          "label": "Iskovskikh–Prokhorov, Fano Varieties (1999)",
          "url": "https://link.springer.com/book/9783540614685",
          "kind": "literature"
        }
      ],
      "caveats": [
        "This is model recognition for every input, including both genus-three and ordinary/special genus-six alternatives.",
        "The final theorem identifying seventeen deformation-equivalence classes is a separate assembly endpoint; a numerical model list alone does not prove it."
      ],
      "dependencies": [
        "genus-bound",
        "g2-recognition",
        "g3-recognition",
        "g4-recognition",
        "g5-recognition",
        "g6-recognition",
        "g7-recognition",
        "g8-recognition",
        "g9-recognition",
        "g10-recognition",
        "g12-recognition",
        "shared"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "family-certificates",
      "title": "Deformation-family certificates",
      "statement": "The seventeen actual numerical keys are nonempty and exhaustive for intrinsic rank-one Fanos, and each key is exactly one class under the established geometric deformation relation.",
      "hypotheses": [
        "The original field is algebraically closed of characteristic zero, at arbitrary Lean universe.",
        "Intrinsic inputs are smooth projective integral Fano threefolds with actual numerical Picard number one. No model or numerical label is supplied to the unlabelled comparison."
      ],
      "conclusion": "Over the original algebraically closed characteristic-zero field at arbitrary Lean universe, each of the seventeen actual rank-one numerical keys is inhabited and its members form exactly one class under the established finite chain of geometric Fano-family links and isomorphisms. Every intrinsic rank-one Fano has a unique actual key, even among arbitrary integer pairs, and two intrinsic inputs are equivalent exactly when they share such a key. The comparison from a member of a fixed key applies to an arbitrary second scheme and proves its Fano membership and matching actual label. Both genus-three and genus-six presentations and all admissible genus-twelve nets are included. No model, index, generator, bundle, K3 or general-member premise is added, and the geometric relation is not replaced by numerical equality.",
      "status": "verified",
      "origin": "accepted original-field Lean theorem",
      "panels": [
        "A",
        "F"
      ],
      "family": "deformation",
      "details": "Over the original algebraically closed characteristic-zero field at arbitrary Lean universe, each of the seventeen actual rank-one numerical keys is inhabited and its members form exactly one class under the established finite chain of geometric Fano-family links and isomorphisms. Every intrinsic rank-one Fano has a unique actual key, even among arbitrary integer pairs, and two intrinsic inputs are equivalent exactly when they share such a key. The comparison from a member of a fixed key applies to an arbitrary second scheme and proves its Fano membership and matching actual label. Both genus-three and genus-six presentations and all admissible genus-twelve nets are included. No model, index, generator, bundle, K3 or general-member premise is added, and the geometric relation is not replaced by numerical equality.",
      "leanDeclarations": [
        "FanoThreefolds.PanelF.FamilyCertificates.familyCertificatesStatement_proved",
        "FanoThreefolds.PanelF.FamilyCertificates.familyCertificates_public_expanded"
      ],
      "evidence": [
        {
          "kind": "verification",
          "label": "Intrinsic deformation-family certificates are accepted at 04ad7cd on 21 December 2026. All 19 recorded checks passed: nine staged checks on seven distinct modules (Recognition and Proof were each checked twice), seven ordinary task builds and three final public-root, expanded public-audit and separate direct Lean checks. Independent review matched eight accepted source hashes, sixteen saved objects/traces, all nineteen successful receipts and log hashes, twelve pins and 150 protected worktree entries. Both endpoint inventories use only propext, Classical.choice and Quot.sound. Two harmless linter warnings remain in the unchanged frozen audit. The same Lean implementation and pinned cached upstream proofs are reused; no fresh downloaded-release build or independently implemented proof kernel is claimed."
        },
        {
          "label": "Iskovskikh–Prokhorov, Fano Varieties (1999)",
          "url": "https://link.springer.com/book/9783540614685",
          "kind": "literature"
        }
      ],
      "caveats": [
        "The actual geometric finite-chain relation is retained, including original-field isomorphisms and rational fibres of smooth proper Fano families over connected separated finite-type bases.",
        "The final explicit quotient-to-key equivalence and seventeen-class cardinality endpoint remains a separate public assembly theorem."
      ],
      "dependencies": [
        "all-existence",
        "connected-families",
        "distinct-labels",
        "exhaustion"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "classification",
      "title": "Exactly 17 rank-one Fano families",
      "statement": "Smooth complex Fano threefolds of Picard number one have exactly 17 deformation families: 1+1+5+10.",
      "hypotheses": [
        "Ground field ℂ; smooth projective integral Fano threefolds, numerical ρ=1."
      ],
      "conclusion": "Smooth complex Fano threefolds of Picard number one have exactly 17 deformation families: 1+1+5+10.",
      "status": "planned",
      "origin": "unassigned",
      "panels": [
        "A",
        "F"
      ],
      "family": "deformation",
      "details": "Ultimate goal. This counts deformation families, not individual isomorphism classes. The 105-family classification also requires all higher Picard numbers and is outside this graph.",
      "leanDeclarations": [],
      "evidence": [
        {
          "label": "Project source and documentation records retained locally.",
          "kind": "source"
        },
        {
          "label": "Iskovskikh–Prokhorov, Fano Varieties (1999)",
          "url": "https://link.springer.com/book/9783540614685",
          "kind": "literature"
        }
      ],
      "caveats": [],
      "dependencies": [
        "rank-reduction",
        "high-index",
        "index-two",
        "index-one",
        "family-certificates"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "euler-polynomial",
      "title": "Euler polynomial and intersection coefficient",
      "statement": "For a proper d-dimensional scheme and an invertible H, χ(Hⁿ) is a rational polynomial of degree at most d for every n∈ℤ, with d! times the coefficient of nᵈ equal to Hᵈ.",
      "hypotheses": [
        "k is a field; X/k is proper of dimension d; H is invertible."
      ],
      "conclusion": "For a proper d-dimensional scheme and an invertible H, χ(Hⁿ) is a rational polynomial of degree at most d for every n∈ℤ, with d! times the coefficient of nᵈ equal to Hᵈ.",
      "status": "verified",
      "origin": "mixed",
      "panels": [
        "G"
      ],
      "family": "shared",
      "details": "Local adapter to the pinned Stacks Euler-polynomial and asymptotic Riemann–Roch results. No ampleness or characteristic-zero assumption is needed for this statement.",
      "leanDeclarations": [
        "FanoThreefolds.tensorEulerPolynomialWithDegree"
      ],
      "evidence": [
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        }
      ],
      "caveats": [],
      "dependencies": [],
      "alternativeDependencies": []
    },
    {
      "id": "ample-negative",
      "title": "Negative ample vanishing in dimension three",
      "statement": "For smooth projective X of dimension three in characteristic zero and ample L, H^q(X,L⁻¹)=0 for 0≤q<3.",
      "hypotheses": [
        "X is a smooth projective integral threefold over an algebraically closed field k of characteristic zero.",
        "Statements are intended at arbitrary Lean universe u unless this node explicitly restricts to ℂ.",
        "L is ample and invertible."
      ],
      "conclusion": "For smooth projective X of dimension three in characteristic zero and ample L, H^q(X,L⁻¹)=0 for 0≤q<3.",
      "status": "verified",
      "origin": "mixed",
      "panels": [
        "G"
      ],
      "family": "shared",
      "details": "Project adapter uses the zero-form case of the pinned MMP Akizuki–Nakano theorem, with Stacks cohomology comparisons.",
      "leanDeclarations": [
        "FanoThreefolds.recognitionNegativeCohomology",
        "MMP.Mori.subsingleton_derivedCohomologyOverField_exteriorPower_tensor_dualSheaf_of_isAmple"
      ],
      "evidence": [
        {
          "label": "Project source and documentation records retained locally.",
          "kind": "source"
        },
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        }
      ],
      "caveats": [
        "This verifies the scoped input used in this project; it is not a new independent semantic audit of the full upstream vanishing library."
      ],
      "dependencies": [],
      "alternativeDependencies": []
    },
    {
      "id": "half-euler",
      "title": "Half-anticanonical Euler formula",
      "statement": "6χ(X,nH)=d·n(n+1)(n+2)+6(n+1) for every integer n, where d=H³.",
      "hypotheses": [
        "X is a smooth projective integral threefold over an algebraically closed field k of characteristic zero.",
        "Statements are intended at arbitrary Lean universe u unless this node explicitly restricts to ℂ.",
        "H is an actual ample invertible sheaf on X, with an isomorphism ω_X⁻¹ ≅ H⊗H."
      ],
      "conclusion": "6χ(X,nH)=d·n(n+1)(n+2)+6(n+1) for every integer n, where d=H³.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "B",
        "C",
        "G"
      ],
      "family": "index2",
      "details": "See the exact statement and evidence; this box is a mathematical summary.",
      "leanDeclarations": [
        "FanoThreefolds.indexTwoEulerPolynomial"
      ],
      "evidence": [
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        }
      ],
      "caveats": [
        "This is not an exact-index-two assertion. H need not be primitive, and ρ=1 is not assumed."
      ],
      "dependencies": [
        "euler-polynomial",
        "ample-negative"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "half-sections",
      "title": "Sections of nonnegative half-anticanonical powers",
      "statement": "For n≥0, h⁰(X,nH)=χ(X,nH)=d·n(n+1)(n+2)/6+n+1. In particular h⁰(H)=d+2 and h⁰(2H)=4d+3.",
      "hypotheses": [
        "X is a smooth projective integral threefold over an algebraically closed field k of characteristic zero.",
        "Statements are intended at arbitrary Lean universe u unless this node explicitly restricts to ℂ.",
        "H is an actual ample invertible sheaf on X, with an isomorphism ω_X⁻¹ ≅ H⊗H."
      ],
      "conclusion": "For n≥0, h⁰(X,nH)=χ(X,nH)=d·n(n+1)(n+2)/6+n+1. In particular h⁰(H)=d+2 and h⁰(2H)=4d+3.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "B",
        "C",
        "G"
      ],
      "family": "index2",
      "details": "See the exact statement and evidence; this box is a mathematical summary.",
      "leanDeclarations": [
        "FanoThreefolds.indexTwoHilbertFunction",
        "FanoThreefolds.indexTwoSectionCount",
        "FanoThreefolds.indexTwoHilbertStatement_proved"
      ],
      "evidence": [
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        }
      ],
      "caveats": [
        "ℙ³ with H=O(2) has d=8 and satisfies these hypotheses. The formula does not prove d≤5."
      ],
      "dependencies": [
        "half-euler"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "picard-numerical",
      "title": "An ample Picard generator gives ρ=1",
      "statement": "If an ample invertible H generates the integral Picard group and there is a proper integral curve, degree against H identifies numerical one-cycle classes with ℝ, so ρ=1.",
      "hypotheses": [
        "X/k is proper in the setting of the project numerical-cycle construction.",
        "Every invertible sheaf is an integral power of the ample H; a proper integral curve exists."
      ],
      "conclusion": "If an ample invertible H generates the integral Picard group and there is a proper integral curve, degree against H identifies numerical one-cycle classes with ℝ, so ρ=1.",
      "status": "verified",
      "origin": "mixed",
      "panels": [
        "D",
        "G"
      ],
      "family": "shared",
      "details": "Uses the pinned MMP numerical one-cycle quotient. This is the direction Picard generator ⇒ numerical Picard number, not its converse.",
      "leanDeclarations": [
        "FanoThreefolds.picardNumber_one_of_ample_picardGenerator"
      ],
      "evidence": [
        {
          "label": "Project source and documentation records retained locally.",
          "kind": "source"
        },
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        }
      ],
      "caveats": [],
      "dependencies": [],
      "alternativeDependencies": []
    },
    {
      "id": "algebraization",
      "title": "Algebraize the formal line-bundle data",
      "statement": "An appropriate coherent finite locally free adic system along an ample Cartier divisor on a proper S₃ variety of dimension at least three admits coherent algebraization.",
      "hypotheses": [
        "The precise properness, ample Cartier, S₃, dimension and adic-system hypotheses of the pinned Stacks theorem hold."
      ],
      "conclusion": "An appropriate coherent finite locally free adic system along an ample Cartier divisor on a proper S₃ variety of dimension at least three admits coherent algebraization.",
      "status": "verified",
      "origin": "axiom_stacks",
      "panels": [
        "G",
        "H"
      ],
      "family": "shared",
      "details": "The exact imported declaration is included in the cubic Picard transitive axiom audit. It also supplies finite local freeness on a neighborhood of the divisor. Applied to ambient ℙ⁴; identifying rank one and extending the resulting line bundle across the complement require additional steps.",
      "leanDeclarations": [
        "Stacks.Algebraization.exists_completion_iso_of_hasPropertySk_three"
      ],
      "evidence": [
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        },
        {
          "label": "Stacks Project, algebraization along an ample divisor, Tag 0EL6",
          "url": "https://stacks.math.columbia.edu/tag/0EL6",
          "kind": "literature"
        }
      ],
      "caveats": [],
      "dependencies": [],
      "alternativeDependencies": []
    },
    {
      "id": "curve-separation",
      "title": "Degree ≥3 on a genus-one curve separates length two",
      "statement": "An ample line bundle L of degree at least three on a proper one-dimensional curve with scalar constants, genus one and trivial dualizing sheaf separates every length-two subscheme.",
      "hypotheses": [
        "k is any field; C/k is proper of dimension one.",
        "h⁰(O_C)=1, genus(C)=1 and ω_C≅O_C.",
        "L is invertible and ample; deg(L)≥3."
      ],
      "conclusion": "An ample line bundle L of degree at least three on a proper one-dimensional curve with scalar constants, genus one and trivial dualizing sheaf separates every length-two subscheme.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "C",
        "G",
        "H"
      ],
      "family": "shared",
      "details": "C may be reducible or nonreduced. The statement uses the actual dualizing sheaf, curve degree and restriction maps; it does not supply such a curve on an arbitrary threefold.",
      "leanDeclarations": [
        "FanoThreefolds.genusOne_separates_of_three_le_degree"
      ],
      "evidence": [
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        }
      ],
      "caveats": [],
      "dependencies": [],
      "alternativeDependencies": []
    },
    {
      "id": "mathlib-linear",
      "title": "Finite-dimensional linear algebra and finite avoidance",
      "statement": "Dimension bounds produce sections in kernels; over an infinite field finitely many proper linear subspaces can be avoided.",
      "hypotheses": [
        "Finite-dimensional vector spaces; an infinite coefficient field for finite avoidance."
      ],
      "conclusion": "Dimension bounds produce sections in kernels; over an infinite field finitely many proper linear subspaces can be avoided.",
      "status": "verified",
      "origin": "mixed",
      "panels": [
        "G"
      ],
      "family": "shared",
      "details": "The public audited package proves rank–nullity and common-kernel dimension bounds for finite families of restrictions. A strict dimension inequality gives a nonzero common solution. Over an infinite field it can avoid any finite collection of subspaces whose intersections with that kernel are proper, including an empty forbidden family. The relative result applies inside a specified positive-dimensional subspace. Exact pinned Mathlib inputs are credited; future geometric applications must prove the required dimension inequalities and properness.",
      "leanDeclarations": [
        "FanoThreefolds.PanelG.linearAvoidanceStatement_proved",
        "FanoThreefolds.PanelG.linearKernelVector_avoiding_of_rankTests"
      ],
      "evidence": [
        {
          "kind": "verification",
          "label": "3 December 2026: public named/expanded checks and matching normal/separate-direct standard-only axiom reports for all 65 declarations in the linear/adjunction suite, including 41 theorems."
        }
      ],
      "caveats": [
        "Finite avoidance requires an infinite coefficient field.",
        "This reusable linear package does not itself prove future geometric restriction surjectivity or regularity."
      ],
      "dependencies": [],
      "alternativeDependencies": []
    },
    {
      "id": "adjunction-interface",
      "title": "Regular-cut adjunction and intersection interfaces",
      "statement": "Translate actual Cartier or regular-sequence cuts into canonical-sheaf and numerical-intersection formulas on the supplied scheme.",
      "hypotheses": [
        "Appropriate smooth ambient and regular immersion/Cartier hypotheses, with coherent duality and dimension assumptions."
      ],
      "conclusion": "Translate actual Cartier or regular-sequence cuts into canonical-sheaf and numerical-intersection formulas on the supplied scheme.",
      "status": "verified",
      "origin": "mixed",
      "panels": [
        "G"
      ],
      "family": "shared",
      "details": "The audited interface gives the smooth-immersion conormal determinant formula, conormal identification for an actual regular Cartier section, and mixed-intersection restriction across that section. For a supplied smooth expected-dimensional projective complete intersection cut out by a positive-degree homogeneous regular sequence, it proves the actual relative canonical twist sum(d_i) − N − 1 and top hyperplane intersection product(d_i). Intermediate hypersurfaces may be singular. The threefold specialization compares actual third differential forms and the hyperplane cube, preserving the supplied immersion and kernel ideal.",
      "leanDeclarations": [
        "FanoThreefolds.PanelG.RegularCut.regularCutInterface_proved",
        "FanoThreefolds.PanelG.RegularCut.completeIntersectionThreefold"
      ],
      "evidence": [
        {
          "kind": "verification",
          "label": "3 December 2026: public named/expanded checks and matching normal/separate-direct standard-only axiom reports for all 65 declarations in the linear/adjunction suite, including 41 theorems."
        }
      ],
      "caveats": [
        "The conormal, smoothness, regular-sequence and intersection hypotheses remain explicit.",
        "No supplied weighted/homogeneous-model invariant package or new model recognition/existence theorem follows without its additional application arguments."
      ],
      "dependencies": [],
      "alternativeDependencies": []
    },
    {
      "id": "fano-vanishing",
      "title": "General Fano structure-sheaf vanishing",
      "statement": "For every smooth projective integral Fano threefold over its original algebraically closed characteristic-zero field, H^q(X,O_X)=0 for every q>0, without any Picard-rank or exact-index assumption.",
      "hypotheses": [
        "The original field k is algebraically closed of characteristic zero, at arbitrary Lean universe.",
        "X is a smooth projective integral threefold over k.",
        "The actual anticanonical invertible sheaf, dual to the third relative differential forms, is ample."
      ],
      "conclusion": "For every smooth projective integral Fano threefold over its original algebraically closed characteristic-zero field, H^q(X,O_X)=0 for every q>0, without any Picard-rank or exact-index assumption.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "G"
      ],
      "family": "shared",
      "details": "The proof uses the established anticanonical-power cohomology vanishing theorem at exponent zero, then transports through the canonical zeroth-tensor-power isomorphism to the actual structure sheaf. The supporting canonical-twist theorem combines negative-ample vanishing and Serre duality over the same field. No rank-one, integral Picard-generator, exact-index, complete-map-generation or model hypothesis enters the endpoint.",
      "leanDeclarations": [
        "FanoThreefolds.PanelG.API20261207.fanoStructureSheafVanishingStatement_proved"
      ],
      "evidence": [
        {
          "kind": "verification",
          "label": "Accepted source 7e1ccac: frozen fresh local replay, public-root import, named and independently expanded arbitrary-universe audit, and separate direct Lean replay; matching transitive axioms exactly propext, Classical.choice and Quot.sound."
        }
      ],
      "caveats": [
        "This cohomology theorem alone does not prove Picard torsion-freeness, higher-rank Fano classification, genus bounds or deformation-family certificates.",
        "It reuses the scoped pinned vanishing and duality inputs; no new proof or independent semantic audit of the entire upstream vanishing library is claimed."
      ],
      "dependencies": [
        "ample-negative"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "picard-torsion",
      "title": "No hidden Picard torsion",
      "statement": "For a smooth projective integral Fano threefold of numerical Picard number one over its original algebraically closed characteristic-zero field, Pic(X) is isomorphic to the integers and has no torsion. Its actual numerical divisor group is additively isomorphic to Pic(X), compatibly with every invertible sheaf degree form.",
      "hypotheses": [
        "The original field k is algebraically closed of characteristic zero, at arbitrary Lean universe u.",
        "X is a smooth projective integral threefold over k.",
        "The actual anticanonical invertible sheaf is ample.",
        "The conventional numerical Picard number is one."
      ],
      "conclusion": "For a smooth projective integral Fano threefold of numerical Picard number one over its original algebraically closed characteristic-zero field, Pic(X) is isomorphic to the integers and has no torsion. Its actual numerical divisor group is additively isomorphic to Pic(X), compatibly with every invertible sheaf degree form.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "G"
      ],
      "family": "shared",
      "details": "The accepted rank-one reduction supplies an actual ample integral Picard generator H. Each line bundle class n[H] has degree form n*d_H. The numerical divisor group is precisely the integer multiples of d_H. A proper curve has positive H-degree, so this form is nonzero. Integer cancellation gives torsion-freeness and an additive Picard-to-numerical equivalence compatible with all invertible sheaves.",
      "leanDeclarations": [
        "FanoThreefolds.PanelG.API20261208.picardComparisonStatement_proved"
      ],
      "evidence": [
        {
          "kind": "verification",
          "label": "Accepted source 4d7763c: fresh task replay, public-root import, named/expanded arbitrary-universe audit and separate direct Lean invocation; matching transitive axioms propext, Classical.choice and Quot.sound."
        }
      ],
      "caveats": [
        "Numerical Picard number one is a hypothesis; no higher-rank Picard comparison theorem is claimed.",
        "This result does not identify deformation families. The proof consumes the existing rank-one reduction; graph arrows describe curated mathematical support rather than exhaustive kernel dependencies."
      ],
      "dependencies": [
        "rank-reduction"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "picard-generator",
      "title": "Primitive ample generator for every ρ=1 Fano",
      "statement": "Pic(X)≅ℤ, with a chosen primitive ample generator H; the anticanonical class is r[H] for a positive integer r.",
      "hypotheses": [
        "X is a smooth projective integral threefold over an algebraically closed field k of characteristic zero.",
        "Statements are intended at arbitrary Lean universe u unless this node explicitly restricts to ℂ.",
        "The conventional numerical Picard number ρ(X) is one.",
        "X is Fano: its actual anticanonical invertible sheaf ω_X⁻¹ is ample."
      ],
      "conclusion": "Pic(X)≅ℤ, with a chosen primitive ample generator H; the anticanonical class is r[H] for a positive integer r.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "G"
      ],
      "family": "shared",
      "details": "The public rank-one primitive-generator theorem derives an actual ample invertible H freely generating the integral Picard group from conventional numerical Picard rank one and the Fano hypotheses. It gives a positive anticanonical power of H. Its exact-index-two specialization identifies that power as two. The general theorem is verified at arbitrary universe over the original algebraically closed characteristic-zero field; the general rank-one upper bound on the Fano index is now verified separately in the index-bound node.",
      "leanDeclarations": [
        "FanoThreefolds.PanelB.DegreeBound.rankOneFanoPrimitiveGeneratorStatement_proved"
      ],
      "evidence": [
        {
          "label": "Project source and documentation records retained locally.",
          "kind": "source"
        },
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        },
        {
          "label": "Iskovskikh–Prokhorov, Fano Varieties (1999)",
          "url": "https://link.springer.com/book/9783540614685",
          "kind": "literature"
        }
      ],
      "caveats": [
        "This result does not supply the general index bound or the higher-index recognition theorems."
      ],
      "dependencies": [],
      "alternativeDependencies": []
    },
    {
      "id": "index-bound",
      "title": "Fano index at most four",
      "statement": "For a smooth complex Fano threefold with −K_X=rH and H primitive ample, 1≤r≤4.",
      "hypotheses": [
        "X is a smooth projective integral threefold over an algebraically closed field k of characteristic zero.",
        "Statements are intended at arbitrary Lean universe u unless this node explicitly restricts to ℂ.",
        "The conventional numerical Picard number ρ(X) is one.",
        "Pic(X)=ℤ[H], with H primitive and ample; −K_X = rH.",
        "X is Fano: its actual anticanonical invertible sheaf ω_X⁻¹ is ample."
      ],
      "conclusion": "For a smooth complex Fano threefold with −K_X=rH and H primitive ample, 1≤r≤4.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "G"
      ],
      "family": "shared",
      "details": "For the supplied actual primitive ample invertible H and positive integer r, an isomorphism from the intrinsic anticanonical sheaf to H raised to r implies 1≤r≤4. The same package derives existence of a greatest positive anticanonical divisibility exponent, bounded between one and four, from conventional numerical Picard rank one and the actual Fano hypotheses. The canonical sheaf is the actual third relative differential forms; roots are actual integer tensor powers. Original algebraically closed characteristic-zero field and arbitrary universe are preserved.",
      "leanDeclarations": [
        "FanoThreefolds.PanelG.generalIndexBoundPackage_proved",
        "FanoThreefolds.PanelG.primitiveFanoIndexBound_proved",
        "FanoThreefolds.PanelG.exactIndexBound_of_primitive"
      ],
      "evidence": [
        {
          "label": "Project source and documentation records retained locally.",
          "kind": "source"
        },
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        },
        {
          "label": "Iskovskikh–Prokhorov, Fano Varieties (1999)",
          "url": "https://link.springer.com/book/9783540614685",
          "kind": "literature"
        }
      ],
      "caveats": [
        "The recorded general bound has the rank-one scope of this node. No arbitrary-Picard-number endpoint is asserted."
      ],
      "dependencies": [
        "picard-generator"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "degree-bound",
      "title": "Exact-index-two degree bound",
      "statement": "If Pic(X)=ℤ[H] and −K_X=2H with H primitive ample, then 1≤H³≤5.",
      "hypotheses": [
        "X is a smooth projective integral threefold over an algebraically closed field k of characteristic zero.",
        "Statements are intended at arbitrary Lean universe u unless this node explicitly restricts to ℂ.",
        "The conventional numerical Picard number ρ(X) is one.",
        "Pic(X)=ℤ[H], with H primitive and ample; −K_X = rH.",
        "r=2.",
        "X is Fano: its actual anticanonical invertible sheaf ω_X⁻¹ is ample."
      ],
      "conclusion": "If Pic(X)=ℤ[H] and −K_X=2H with H primitive ample, then 1≤H³≤5.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "B"
      ],
      "family": "index2",
      "details": "The unconditional primitive bound 1 ≤ H³ ≤ 5 and the exact-index-two allowed-degree theorem are publicly verified. Smooth integral hyperplane members are del Pezzo surfaces with canonical square H³. The ordinary pencil excludes degrees seven through nine. In degree six a marked pencil, integral residual curve, generic Picard generation and descended opposite exceptional curve give the final contradiction. The separate numerical-rank-one reduction constructs the actual integral ample generator. These results are premises already discharged in the five-model theorem, not assumptions left open.",
      "leanDeclarations": [
        "FanoThreefolds.PanelB.DegreeBound.primitiveIndexTwoDegreeBoundStatement_proved",
        "FanoThreefolds.PanelB.DegreeBound.rankOneExactIndexTwoAllowedDegreesStatement_proved"
      ],
      "evidence": [
        {
          "label": "Project source and documentation records retained locally.",
          "kind": "source"
        },
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        },
        {
          "label": "Iskovskikh–Prokhorov, Fano Varieties (1999)",
          "url": "https://link.springer.com/book/9783540614685",
          "kind": "literature"
        }
      ],
      "caveats": [
        "This result does not supply the general index bound or the higher-index recognition theorems."
      ],
      "dependencies": [
        "picard-generator",
        "half-sections"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "p3-construction",
      "title": "ℙ³ is the index-four model",
      "statement": "ℙ³ has Pic=ℤ[O(1)], −K=4H, H³=1, (−K)³=64 and ρ=1.",
      "hypotheses": [
        "Ground field ℂ; H=O_{ℙ³}(1)."
      ],
      "conclusion": "ℙ³ has Pic=ℤ[O(1)], −K=4H, H³=1, (−K)³=64 and ρ=1.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "G"
      ],
      "family": "index4",
      "details": "For actual polynomial Proj P³ over the original field, with its actual Serre O(1), the package proves smoothness, projectivity, integrality, dimension three, intrinsic canonical sheaf O(−4), ampleness, H³=1 and anticanonical cube 64, the integral Picard group freely generated by H, numerical Picard number one and exact index four. The existence endpoint also proves nonemptiness of that same actual model. The algebraic theorem holds over every original algebraically closed characteristic-zero field at arbitrary universe, including the complex specialization displayed in this box.",
      "leanDeclarations": [
        "FanoThreefolds.PanelG.projectiveThreeSpaceInvariants_proved",
        "FanoThreefolds.PanelG.projectiveThreeSpaceExistence_proved",
        "FanoThreefolds.PanelG.indexFourPackage_proved"
      ],
      "evidence": [
        {
          "label": "Project source and documentation records retained locally.",
          "kind": "source"
        },
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        },
        {
          "label": "Iskovskikh–Prokhorov, Fano Varieties (1999)",
          "url": "https://link.springer.com/book/9783540614685",
          "kind": "literature"
        }
      ],
      "caveats": [
        "The invariant-bearing actual model and its nonemptiness are proved. This node does not provide a deformation-family certificate."
      ],
      "dependencies": [],
      "alternativeDependencies": []
    },
    {
      "id": "p3-recognition",
      "title": "Recognise index four as ℙ³",
      "statement": "A smooth complex rank-one Fano with primitive −K=4H is isomorphic over ℂ to ℙ³, carrying H to O(1).",
      "hypotheses": [
        "X is a smooth projective integral threefold over an algebraically closed field k of characteristic zero.",
        "Statements are intended at arbitrary Lean universe u unless this node explicitly restricts to ℂ.",
        "The conventional numerical Picard number ρ(X) is one.",
        "Pic(X)=ℤ[H], with H primitive and ample; −K_X = rH.",
        "r=4.",
        "X is Fano: its actual anticanonical invertible sheaf ω_X⁻¹ is ample."
      ],
      "conclusion": "A smooth complex rank-one Fano with primitive −K=4H is isomorphic over ℂ to ℙ³, carrying H to O(1).",
      "status": "verified",
      "origin": "project",
      "panels": [
        "G"
      ],
      "family": "index4",
      "details": "With the supplied primitive ample H and actual anticanonical fourth-root isomorphism, recognition constructs an actual scheme isomorphism over the original field from X to polynomial projective three-space. The pullback of its actual O(1) is isomorphic to the supplied H. The complete linear system gives a finite flat map whose degree is one. The original algebraically closed characteristic-zero field, arbitrary universe and actual polarization are retained.",
      "leanDeclarations": [
        "FanoThreefolds.PanelG.primitiveIndexFourRecognition_proved",
        "FanoThreefolds.PanelG.indexFourPackage_proved"
      ],
      "evidence": [
        {
          "label": "Project source and documentation records retained locally.",
          "kind": "source"
        },
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        },
        {
          "label": "Iskovskikh–Prokhorov, Fano Varieties (1999)",
          "url": "https://link.springer.com/book/9783540614685",
          "kind": "literature"
        }
      ],
      "caveats": [
        "The primitive H and actual fourth-root isomorphism are inputs. The conventional-input interface is now verified in the rank-one reduction and high-index assembly nodes."
      ],
      "dependencies": [
        "index-bound"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "quadric-construction",
      "title": "A smooth quadric is the index-three model",
      "statement": "A smooth quadric Q³⊂ℙ⁴ has Pic=ℤ[H], −K=3H, H³=2, (−K)³=54 and ρ=1.",
      "hypotheses": [
        "Ground field ℂ; Q is a smooth quadratic hypersurface in ℙ⁴; H is the restricted O(1)."
      ],
      "conclusion": "A smooth quadric Q³⊂ℙ⁴ has Pic=ℤ[H], −K=3H, H³=2, (−K)³=54 and ρ=1.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "G"
      ],
      "family": "index3",
      "details": "Every supplied closed immersion whose full scheme-theoretic kernel equals the zero ideal of a nonzero homogeneous quadratic form in polynomial P⁴, and whose structure map is smooth, has the full invariant package on that supplied scheme: smooth projective integral dimension three, intrinsic canonical sheaf O(−3), ample restricted O(1) and anticanonical sheaf, H³=2, anticanonical cube 54, Pic=Z[H], numerical Picard number one and exact index three. The existence endpoint gives the actual diagonal equation x0²+x1²+x2²+x3²+x4², with a nonempty smooth zero scheme. The algebraic statements retain the original algebraically closed characteristic-zero field and arbitrary universe.",
      "leanDeclarations": [
        "FanoThreefolds.PanelG.smoothQuadricThreefold_proved",
        "FanoThreefolds.PanelG.smoothQuadricThreefoldExistence_proved",
        "FanoThreefolds.PanelG.indexThreePackage_proved"
      ],
      "evidence": [
        {
          "label": "Project source and documentation records retained locally.",
          "kind": "source"
        },
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        },
        {
          "label": "Iskovskikh–Prokhorov, Fano Varieties (1999)",
          "url": "https://link.springer.com/book/9783540614685",
          "kind": "literature"
        }
      ],
      "caveats": [
        "This is a single quadratic hypersurface in P⁴. The existing degree-four model is an intersection of two quadrics in P⁵ and is a separate construction. No deformation-family certificate is asserted."
      ],
      "dependencies": [],
      "alternativeDependencies": []
    },
    {
      "id": "quadric-recognition",
      "title": "Recognise index three as Q³",
      "statement": "A smooth complex rank-one Fano with primitive −K=3H is a smooth quadric hypersurface in ℙ⁴, with its hyperplane polarization.",
      "hypotheses": [
        "X is a smooth projective integral threefold over an algebraically closed field k of characteristic zero.",
        "Statements are intended at arbitrary Lean universe u unless this node explicitly restricts to ℂ.",
        "The conventional numerical Picard number ρ(X) is one.",
        "Pic(X)=ℤ[H], with H primitive and ample; −K_X = rH.",
        "r=3.",
        "X is Fano: its actual anticanonical invertible sheaf ω_X⁻¹ is ample."
      ],
      "conclusion": "A smooth complex rank-one Fano with primitive −K=3H is a smooth quadric hypersurface in ℙ⁴, with its hyperplane polarization.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "G"
      ],
      "family": "index3",
      "details": "With the supplied primitive ample H and actual anticanonical third-root isomorphism, recognition constructs a closed immersion into actual polynomial P⁴ over the original field, identifies the supplied H with the restricted actual O(1), and proves that the entire scheme-theoretic kernel is the ideal of a nonzero homogeneous quadratic form. Smoothness comes from the supplied smooth X. The original algebraically closed characteristic-zero field, arbitrary universe and actual polarization are retained. The integrated proof source has one local tensor-category helper renamed to avoid an import-name collision; its type, body, local scope and all theorem bodies are unchanged. The original isolated source is retained separately in the integration-adaptation record.",
      "leanDeclarations": [
        "FanoThreefolds.PanelG.primitiveIndexThreeRecognition_proved",
        "FanoThreefolds.PanelG.indexThreePackage_proved"
      ],
      "evidence": [
        {
          "label": "Project source and documentation records retained locally.",
          "kind": "source"
        },
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        },
        {
          "label": "Iskovskikh–Prokhorov, Fano Varieties (1999)",
          "url": "https://link.springer.com/book/9783540614685",
          "kind": "literature"
        }
      ],
      "caveats": [
        "The primitive H and actual third-root isomorphism are inputs. The conventional-input interface is now verified in the rank-one reduction and high-index assembly nodes."
      ],
      "dependencies": [
        "index-bound"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "cubic-model",
      "title": "Cubic polarized model theorem",
      "statement": "The supplied smooth cubic model has the Fano, Picard and index invariants; conversely ample H with −K=2H and H³=3 gives that cubic model on the original X.",
      "hypotheses": [
        "X is a smooth projective integral threefold over an algebraically closed field k of characteristic zero.",
        "Statements are intended at arbitrary Lean universe u unless this node explicitly restricts to ℂ.",
        "One direction supplies a smooth cubic embedding; the other supplies ample H, ω_X⁻¹≅H² and H³=3."
      ],
      "conclusion": "The supplied smooth cubic model has the Fano, Picard and index invariants; conversely ample H with −K=2H and H³=3 gives that cubic model on the original X.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "B",
        "H"
      ],
      "family": "index2",
      "details": "See the exact statement and evidence; this box is a mathematical summary.",
      "leanDeclarations": [],
      "evidence": [
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        }
      ],
      "caveats": [
        "A nonempty connected parameter-family certificate is a separate open result."
      ],
      "dependencies": [
        "cubic-construction",
        "cubic-picard",
        "cubic-index",
        "cubic-rho",
        "cubic-recognition"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "cubic-construction",
      "title": "Supplied cubic → Fano threefold",
      "statement": "A supplied smooth nonzero cubic X⊂ℙ⁴ is projective integral of dimension three, with ω_X≅O_X(−2), ample −K_X, H³=3 and (−K_X)³=24.",
      "hypotheses": [
        "k algebraically closed of characteristic zero, arbitrary universe u.",
        "A closed immersion of the supplied X into ℙ⁴ has image ideal generated by a nonzero cubic and X is smooth over k."
      ],
      "conclusion": "A supplied smooth nonzero cubic X⊂ℙ⁴ is projective integral of dimension three, with ω_X≅O_X(−2), ample −K_X, H³=3 and (−K_X)³=24.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "H"
      ],
      "family": "index2",
      "details": "Actual-scheme canonical and intersection comparisons are included. The result is not merely a construction of the literal equation zero scheme.",
      "leanDeclarations": [
        "FanoThreefolds.cubicThreefoldStatement_proved"
      ],
      "evidence": [
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        }
      ],
      "caveats": [],
      "dependencies": [],
      "alternativeDependencies": []
    },
    {
      "id": "cubic-index",
      "title": "Cubic has exact Fano index two",
      "statement": "For the supplied smooth cubic, two is the greatest positive tensor-root exponent of ω_X⁻¹.",
      "hypotheses": [
        "The supplied smooth cubic and H from the construction theorem."
      ],
      "conclusion": "For the supplied smooth cubic, two is the greatest positive tensor-root exponent of ω_X⁻¹.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "H"
      ],
      "family": "index2",
      "details": "Trilinearity gives 24=r³L³ for every anticanonical root; positive r is bounded by two, and H realizes r=2. Does not assume Pic=ℤ.",
      "leanDeclarations": [
        "FanoThreefolds.cubicIndexTwoStatement_proved",
        "FanoThreefolds.cubicAnticanonicalIndex_isGreatest"
      ],
      "evidence": [
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        }
      ],
      "caveats": [],
      "dependencies": [
        "cubic-construction"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "cubic-formal-lifts",
      "title": "Lift cubic line bundles through all thickenings",
      "statement": "Every line bundle on the cubic has compatible Picard lifts to all powers of its Cartier ideal in ℙ⁴.",
      "hypotheses": [
        "The supplied smooth nonzero cubic divisor in ℙ⁴."
      ],
      "conclusion": "Every line bundle on the cubic has compatible Picard lifts to all powers of its Cartier ideal in ℙ⁴.",
      "status": "verified",
      "origin": "mixed",
      "panels": [
        "H"
      ],
      "family": "index2",
      "details": "Uses H¹ and H² vanishing on Cartier thickenings, the square-zero Picard obstruction sequence and actual compatible invertible representatives.",
      "leanDeclarations": [
        "FanoThreefolds.thickening_picard_obstruction_zero",
        "FanoThreefolds.exists_compatible_picard_idealPowers",
        "FanoThreefolds.exists_picard_idealPowerStageModules"
      ],
      "evidence": [
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        }
      ],
      "caveats": [],
      "dependencies": [],
      "alternativeDependencies": []
    },
    {
      "id": "cubic-ambient-extension",
      "title": "Extend a cubic line bundle to ℙ⁴",
      "statement": "Every line bundle on the supplied cubic is the restriction of an invertible sheaf on ambient ℙ⁴.",
      "hypotheses": [
        "The supplied smooth nonzero cubic; the ample Cartier divisor, S₃ and factorial ambient-stalk conditions are verified for ℙ⁴."
      ],
      "conclusion": "Every line bundle on the supplied cubic is the restriction of an invertible sheaf on ambient ℙ⁴.",
      "status": "verified",
      "origin": "mixed",
      "panels": [
        "H"
      ],
      "family": "index2",
      "details": "Algebraize the formal lift, obtain local freeness near the divisor, then extend across the factorial complement.",
      "leanDeclarations": [
        "FanoThreefolds.exists_ambient_picardClass_of_idealPowerStageModules",
        "FanoThreefolds.surjective_pullbackPicardHom_cubic"
      ],
      "evidence": [
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        }
      ],
      "caveats": [],
      "dependencies": [
        "cubic-formal-lifts",
        "algebraization"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "cubic-picard",
      "title": "Integral Picard group of a cubic",
      "statement": "n↦n[H] is an additive isomorphism ℤ≅Pic(X), and every invertible sheaf is a unique integral tensor power of H.",
      "hypotheses": [
        "The supplied smooth cubic over its original algebraically closed characteristic-zero field."
      ],
      "conclusion": "n↦n[H] is an additive isomorphism ℤ≅Pic(X), and every invertible sheaf is a unique integral tensor power of H.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "H"
      ],
      "family": "index2",
      "details": "Ambient line bundles are Serre twists; intersection with H² and H³=3 proves distinct powers give distinct Picard classes.",
      "leanDeclarations": [
        "FanoThreefolds.cubicHyperplanePicardEquiv_exists",
        "FanoThreefolds.cubicInvertibleSheaf_unique_hyperplanePower"
      ],
      "evidence": [
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        }
      ],
      "caveats": [],
      "dependencies": [
        "cubic-ambient-extension",
        "cubic-construction"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "cubic-rho",
      "title": "Numerical Picard number of a cubic",
      "statement": "The conventional numerical Picard number of the supplied smooth cubic is one.",
      "hypotheses": [
        "The supplied smooth cubic."
      ],
      "conclusion": "The conventional numerical Picard number of the supplied smooth cubic is one.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "H"
      ],
      "family": "index2",
      "details": "See the exact statement and evidence; this box is a mathematical summary.",
      "leanDeclarations": [
        "FanoThreefolds.cubicPicardNumberStatement_proved"
      ],
      "evidence": [
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        }
      ],
      "caveats": [],
      "dependencies": [
        "cubic-picard",
        "picard-numerical"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "cubic-sections",
      "title": "Cubic intrinsic Euler and section counts",
      "statement": "For intrinsic H with H³=3, χ(nH)=((n+1)³+(n+1))/2 for n∈ℤ; h⁰(H)=5 and nonnegative twists have this Hilbert function.",
      "hypotheses": [
        "X is a smooth projective integral threefold over an algebraically closed field k of characteristic zero.",
        "Statements are intended at arbitrary Lean universe u unless this node explicitly restricts to ℂ.",
        "H is an actual ample invertible sheaf on X, with an isomorphism ω_X⁻¹ ≅ H⊗H.",
        "H³ = 3. No Picard-number or primitive-generator hypothesis is assumed."
      ],
      "conclusion": "For intrinsic H with H³=3, χ(nH)=((n+1)³+(n+1))/2 for n∈ℤ; h⁰(H)=5 and nonnegative twists have this Hilbert function.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "H"
      ],
      "family": "index2",
      "details": "This cubic formula was proved before the parameterized degree-d formula. No historical dependency on that later theorem is asserted.",
      "leanDeclarations": [
        "FanoThreefolds.recognitionSectionCount",
        "FanoThreefolds.recognitionEulerPolynomial",
        "FanoThreefolds.recognitionHilbertFunction"
      ],
      "evidence": [
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        }
      ],
      "caveats": [],
      "dependencies": [],
      "alternativeDependencies": []
    },
    {
      "id": "cubic-fixed-parity",
      "title": "Fixed-divisor intersection obstruction",
      "statement": "In the cubic intrinsic setting, a nonzero fixed divisor forces positive mixed intersection terms and parity constraints yielding H³≥4.",
      "hypotheses": [
        "X is a smooth projective integral threefold over an algebraically closed field k of characteristic zero.",
        "Statements are intended at arbitrary Lean universe u unless this node explicitly restricts to ℂ.",
        "H is an actual ample invertible sheaf on X, with an isomorphism ω_X⁻¹ ≅ H⊗H.",
        "H³ = 3. No Picard-number or primitive-generator hypothesis is assumed.",
        "Assume for contradiction that |H| has a nonzero fixed divisorial part."
      ],
      "conclusion": "In the cubic intrinsic setting, a nonzero fixed divisor forces positive mixed intersection terms and parity constraints yielding H³≥4.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "H"
      ],
      "family": "index2",
      "details": "The proof subtracts fixed prime components, uses residual section ranks and actual proper-intersection degrees, then uses parity. It does not assume an integral general member of |H|.",
      "leanDeclarations": [],
      "evidence": [
        {
          "label": "Project source and documentation records retained locally.",
          "kind": "source"
        },
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        }
      ],
      "caveats": [],
      "dependencies": [],
      "alternativeDependencies": []
    },
    {
      "id": "cubic-no-fixed",
      "title": "No fixed divisor for intrinsic cubic data",
      "statement": "Every integral closed surface in X has some H-section restricting nontrivially to it; |H| has no fixed prime divisor.",
      "hypotheses": [
        "X is a smooth projective integral threefold over an algebraically closed field k of characteristic zero.",
        "Statements are intended at arbitrary Lean universe u unless this node explicitly restricts to ℂ.",
        "H is an actual ample invertible sheaf on X, with an isomorphism ω_X⁻¹ ≅ H⊗H.",
        "H³ = 3. No Picard-number or primitive-generator hypothesis is assumed."
      ],
      "conclusion": "Every integral closed surface in X has some H-section restricting nontrivially to it; |H| has no fixed prime divisor.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "H"
      ],
      "family": "index2",
      "details": "See the exact statement and evidence; this box is a mathematical summary.",
      "leanDeclarations": [
        "FanoThreefolds.intrinsicCubicNoFixedDivisor_proved"
      ],
      "evidence": [
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        }
      ],
      "caveats": [],
      "dependencies": [
        "cubic-fixed-parity"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "cubic-regular-curves",
      "title": "Regular cubic section curves: genus and lifting",
      "statement": "For a supplied nonzero H-section and a second section regular on its divisor, the intersection curve has scalar constants, genus one, trivial dualizing sheaf and H-degree three; sections lift through the restriction ladder.",
      "hypotheses": [
        "X is a smooth projective integral threefold over an algebraically closed field k of characteristic zero.",
        "Statements are intended at arbitrary Lean universe u unless this node explicitly restricts to ℂ.",
        "H is an actual ample invertible sheaf on X, with an isomorphism ω_X⁻¹ ≅ H⊗H.",
        "H³ = 3. No Picard-number or primitive-generator hypothesis is assumed.",
        "The two successive sections are regular; reducedness and irreducibility are not assumed."
      ],
      "conclusion": "For a supplied nonzero H-section and a second section regular on its divisor, the intersection curve has scalar constants, genus one, trivial dualizing sheaf and H-degree three; sections lift through the restriction ladder.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "H"
      ],
      "family": "index2",
      "details": "A conditional regular-cut calculation, not an existence theorem for reduced cuts.",
      "leanDeclarations": [
        "FanoThreefolds.recognitionRegularSectionCurve",
        "FanoThreefolds.recognitionFundamentalMemberRestriction",
        "FanoThreefolds.recognitionCompositeRestrictionSurjective",
        "FanoThreefolds.regularPairDualizingTrivial"
      ],
      "evidence": [
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        }
      ],
      "caveats": [],
      "dependencies": [],
      "alternativeDependencies": []
    },
    {
      "id": "cubic-curve-tests",
      "title": "Separate length two on the actual regular curve",
      "statement": "Every regular two-section curve arising from the intrinsic cubic hypotheses has surjective restriction to all length-two closed subschemes for H restricted to the curve.",
      "hypotheses": [
        "X is a smooth projective integral threefold over an algebraically closed field k of characteristic zero.",
        "Statements are intended at arbitrary Lean universe u unless this node explicitly restricts to ℂ.",
        "H is an actual ample invertible sheaf on X, with an isomorphism ω_X⁻¹ ≅ H⊗H.",
        "H³ = 3. No Picard-number or primitive-generator hypothesis is assumed.",
        "A supplied regular pair defines the curve."
      ],
      "conclusion": "Every regular two-section curve arising from the intrinsic cubic hypotheses has surjective restriction to all length-two closed subschemes for H restricted to the curve.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "H"
      ],
      "family": "index2",
      "details": "Duality and Euler-degree estimates work even on nonreduced curves. The later general degree≥3 lemma abstracts this argument.",
      "leanDeclarations": [
        "FanoThreefolds.fixedRegularPair_separates"
      ],
      "evidence": [
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        }
      ],
      "caveats": [],
      "dependencies": [
        "cubic-regular-curves"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "cubic-generation",
      "title": "H is globally generated on original X",
      "statement": "All stalks of the given H are generated by its actual global sections on X.",
      "hypotheses": [
        "X is a smooth projective integral threefold over an algebraically closed field k of characteristic zero.",
        "Statements are intended at arbitrary Lean universe u unless this node explicitly restricts to ℂ.",
        "H is an actual ample invertible sheaf on X, with an isomorphism ω_X⁻¹ ≅ H⊗H.",
        "H³ = 3. No Picard-number or primitive-generator hypothesis is assumed."
      ],
      "conclusion": "All stalks of the given H are generated by its actual global sections on X.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "H"
      ],
      "family": "index2",
      "details": "Finite avoidance constructs regular cuts, and generation lifts from the curve to the divisor and to X. Generation is on X itself, not merely on a blowup.",
      "leanDeclarations": [
        "FanoThreefolds.intrinsicCubicGlobalGeneration_proved"
      ],
      "evidence": [
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        }
      ],
      "caveats": [],
      "dependencies": [
        "cubic-no-fixed",
        "cubic-curve-tests"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "cubic-separation",
      "title": "H separates every length-two subscheme of X",
      "statement": "For every length-two closed subscheme Z⊂X, H⁰(X,H)→H⁰(Z,H|Z) is surjective.",
      "hypotheses": [
        "X is a smooth projective integral threefold over an algebraically closed field k of characteristic zero.",
        "Statements are intended at arbitrary Lean universe u unless this node explicitly restricts to ℂ.",
        "H is an actual ample invertible sheaf on X, with an isomorphism ω_X⁻¹ ≅ H⊗H.",
        "H³ = 3. No Picard-number or primitive-generator hypothesis is assumed."
      ],
      "conclusion": "For every length-two closed subscheme Z⊂X, H⁰(X,H)→H⁰(Z,H|Z) is surjective.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "H"
      ],
      "family": "index2",
      "details": "Includes tangent double points, not just pairs of distinct geometric points. Regular cuts through Z and restriction lifting supply the proof.",
      "leanDeclarations": [
        "FanoThreefolds.intrinsicCubicSeparation_proved"
      ],
      "evidence": [
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        }
      ],
      "caveats": [],
      "dependencies": [
        "cubic-no-fixed",
        "cubic-curve-tests",
        "cubic-generation"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "cubic-embedding",
      "title": "Complete |H| embeds X into ℙ⁴",
      "statement": "H is very ample; its five sections give an over-k closed immersion X→ℙ⁴ carrying O(1) to H.",
      "hypotheses": [
        "X is a smooth projective integral threefold over an algebraically closed field k of characteristic zero.",
        "Statements are intended at arbitrary Lean universe u unless this node explicitly restricts to ℂ.",
        "H is an actual ample invertible sheaf on X, with an isomorphism ω_X⁻¹ ≅ H⊗H.",
        "H³ = 3. No Picard-number or primitive-generator hypothesis is assumed."
      ],
      "conclusion": "H is very ample; its five sections give an over-k closed immersion X→ℙ⁴ carrying O(1) to H.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "H"
      ],
      "family": "index2",
      "details": "See the exact statement and evidence; this box is a mathematical summary.",
      "leanDeclarations": [
        "FanoThreefolds.recognitionEmbedding_of_degreeTwo"
      ],
      "evidence": [
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        }
      ],
      "caveats": [],
      "dependencies": [
        "cubic-separation",
        "cubic-sections"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "cubic-ideal",
      "title": "The entire image ideal is one cubic",
      "statement": "For a supplied H-polarized closed embedding into ℙ⁴, the scheme-theoretic image ideal is generated by a nonzero homogeneous cubic.",
      "hypotheses": [
        "X is a smooth projective integral threefold over an algebraically closed field k of characteristic zero.",
        "Statements are intended at arbitrary Lean universe u unless this node explicitly restricts to ℂ.",
        "H is an actual ample invertible sheaf on X, with an isomorphism ω_X⁻¹ ≅ H⊗H.",
        "H³ = 3. No Picard-number or primitive-generator hypothesis is assumed.",
        "An over-k closed embedding into ℙ⁴ pulls O(1) back to H."
      ],
      "conclusion": "For a supplied H-polarized closed embedding into ℙ⁴, the scheme-theoretic image ideal is generated by a nonzero homogeneous cubic.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "H"
      ],
      "family": "index2",
      "details": "The Hilbert function first gives a cubic relation; the ideal and dimension argument identifies the whole subscheme. A relation alone would not suffice.",
      "leanDeclarations": [],
      "evidence": [
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        }
      ],
      "caveats": [],
      "dependencies": [
        "cubic-sections"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "cubic-recognition",
      "title": "Intrinsic cubic recognition",
      "statement": "Ample H with ω_X⁻¹≅H² and H³=3 is the restricted hyperplane of a smooth cubic embedding of the original X into ℙ⁴.",
      "hypotheses": [
        "X is a smooth projective integral threefold over an algebraically closed field k of characteristic zero.",
        "Statements are intended at arbitrary Lean universe u unless this node explicitly restricts to ℂ.",
        "H is an actual ample invertible sheaf on X, with an isomorphism ω_X⁻¹ ≅ H⊗H.",
        "H³ = 3. No Picard-number or primitive-generator hypothesis is assumed."
      ],
      "conclusion": "Ample H with ω_X⁻¹≅H² and H³=3 is the restricted hyperplane of a smooth cubic embedding of the original X into ℙ⁴.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "B",
        "H"
      ],
      "family": "index2",
      "details": "See the exact statement and evidence; this box is a mathematical summary.",
      "leanDeclarations": [
        "FanoThreefolds.intrinsicCubicRecognitionStatement_proved"
      ],
      "evidence": [
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        }
      ],
      "caveats": [],
      "dependencies": [
        "cubic-embedding",
        "cubic-ideal"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "cubic-reduced-pair",
      "title": "Reduced regular pairs after generation",
      "statement": "There are two H-sections forming a regular pair whose curve is reduced and has length one at each generic point.",
      "hypotheses": [
        "X is a smooth projective integral threefold over an algebraically closed field k of characteristic zero.",
        "Statements are intended at arbitrary Lean universe u unless this node explicitly restricts to ℂ.",
        "H is an actual ample invertible sheaf on X, with an isomorphism ω_X⁻¹ ≅ H⊗H.",
        "H³ = 3. No Picard-number or primitive-generator hypothesis is assumed."
      ],
      "conclusion": "There are two H-sections forming a regular pair whose curve is reduced and has length one at each generic point.",
      "status": "verified",
      "origin": "mixed",
      "panels": [
        "H"
      ],
      "family": "index2",
      "details": "Uses Bertini after global generation. This result is not fed back into the earlier proof of global generation, so the displayed argument is not circular.",
      "leanDeclarations": [
        "FanoThreefolds.intrinsicCubic_exists_reducedRegularPair",
        "FanoThreefolds.intrinsicCubic_exists_multiplicityOnePair"
      ],
      "evidence": [
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        }
      ],
      "caveats": [],
      "dependencies": [
        "cubic-generation"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "cubic-existence",
      "title": "A nonempty smooth cubic family",
      "statement": "Smooth cubic equations in five variables form a nonempty parameter locus giving smooth cubic threefolds with the supplied-model invariants.",
      "hypotheses": [
        "Ground field ℂ; nonzero homogeneous cubic equations up to scaling."
      ],
      "conclusion": "Smooth cubic equations in five variables form a nonempty parameter locus giving smooth cubic threefolds with the supplied-model invariants.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "B",
        "F"
      ],
      "family": "index2",
      "details": "Verified in an isolated checkout at 17:33:54 UTC on 28 November 2026. The complete accepted arbitrary-universe parameter-family statement is proved over every original algebraically closed characteristic-zero field. It constructs the actual nonempty full smooth open in projective coefficient space, a proper smooth family of relative dimension three, the flat universal projection, every prescribed actual polarized Cartesian cubic fibre, smoothness exactly on the parameter open, the supplied Fano/integral Picard/numerical Picard/exact-index-two package, and scalar invariance. Fresh Target, Proof and Audit builds and separate direct Lean replay all passed; eight matching transitive axiom reports use only propext, Classical.choice and Quot.sound. All 13 proof modules compiled. The receipt preserves 158 frozen files and eleven dependency pins. The theorem is now integrated and publicly verified in the main library at 7625fbd, under the combined 26-report normal and separate-direct production audit.",
      "leanDeclarations": [
        "FanoThreefolds.PanelB.CubicFamily.cubicParameterFamilyStatement_proved",
        "FanoThreefolds.PanelB.CubicFamily.cubicFiberStatement_proved",
        "FanoThreefolds.PanelB.CubicFamily.fermatEquation_smooth",
        "FanoThreefolds.PanelB.CubicFamily.universalProjection_flat",
        "FanoThreefolds.PanelB.CubicFamily.universalProjection_relativeDimension",
        "FanoThreefolds.PanelB.CubicFamily.smoothDimension_over_fullSmoothParameterOpen",
        "FanoThreefolds.PanelB.CubicFamily.parameter_mem_smooth_iff",
        "FanoThreefolds.PanelB.CubicFamily.invariants_of_parameter_mem"
      ],
      "evidence": [
        {
          "label": "Project source and documentation records retained locally.",
          "kind": "source"
        },
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        },
        {
          "label": "Iskovskikh–Prokhorov, Fano Varieties (1999)",
          "url": "https://link.springer.com/book/9783540614685",
          "kind": "literature"
        }
      ],
      "caveats": [
        "Integrated and publicly verified at main-library checkpoint 7625fbd. The combined normal and separate-direct production audit preserves the exact endpoint and its field, universe and polarization hypotheses.",
        "The theorem holds over each original algebraically closed characteristic-zero field at arbitrary Lean universe, so it covers the displayed complex-field target.",
        "The full parameter-family theorem does not assert connectedness of a moduli/deformation base or a single deformation class.",
        "Accepted mathematical sources are published in the linked release. Detailed private audit records and working logs remain private."
      ],
      "dependencies": [
        "cubic-model"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "quadrics-model",
      "title": "Degree-four polarized model package",
      "statement": "The degree-four polarized model is characterised in both directions: ample H with ω_X⁻¹≅H² and H³=4 gives a smooth two-quadric embedding, and every supplied smooth regular intersection has the exact Fano, integral Picard and numerical Picard invariants.",
      "hypotheses": [
        "X is a smooth projective integral threefold over an algebraically closed field k of characteristic zero.",
        "Statements are intended at arbitrary Lean universe u unless this node explicitly restricts to ℂ.",
        "H is an actual ample invertible sheaf on X, with an isomorphism ω_X⁻¹ ≅ H⊗H.",
        "H³ = 4. No Picard-number or primitive-generator hypothesis is assumed."
      ],
      "conclusion": "The degree-four polarized model is characterised in both directions: ample H with ω_X⁻¹≅H² and H³=4 gives a smooth two-quadric embedding, and every supplied smooth regular intersection has the exact Fano, integral Picard and numerical Picard invariants.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "B"
      ],
      "family": "index2",
      "details": "Both geometric directions and an explicit smooth nonempty example are verified at 3d19f62, together with the parameterized all-integer Hilbert formula. The intrinsic direction assumes no primitive-generator or Picard-number hypothesis. The family-level classification obligations remain open.",
      "leanDeclarations": [
        "FanoThreefolds.intrinsicTwoQuadricsRecognitionStatement_proved",
        "FanoThreefolds.smoothTwoQuadricsStatement_proved",
        "FanoThreefolds.smoothTwoQuadricsExistenceStatement_proved"
      ],
      "evidence": [
        {
          "label": "Project source and documentation records retained locally.",
          "kind": "source"
        },
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        }
      ],
      "caveats": [
        "This is not yet a proof that all degree-four models constitute one deformation family."
      ],
      "dependencies": [
        "quadrics-recognition",
        "quadrics-construction",
        "quadrics-existence"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "quadrics-counts",
      "title": "Six sections, nineteen quadratic sections",
      "statement": "For degree-four intrinsic data, h⁰(H)=6 and h⁰(2H)=19.",
      "hypotheses": [
        "X is a smooth projective integral threefold over an algebraically closed field k of characteristic zero.",
        "Statements are intended at arbitrary Lean universe u unless this node explicitly restricts to ℂ.",
        "H is an actual ample invertible sheaf on X, with an isomorphism ω_X⁻¹ ≅ H⊗H.",
        "H³ = 4. No Picard-number or primitive-generator hypothesis is assumed."
      ],
      "conclusion": "For degree-four intrinsic data, h⁰(H)=6 and h⁰(2H)=19.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "C"
      ],
      "family": "index2",
      "details": "See the exact statement and evidence; this box is a mathematical summary.",
      "leanDeclarations": [
        "FanoThreefolds.indexTwoSectionCount"
      ],
      "evidence": [
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        }
      ],
      "caveats": [],
      "dependencies": [
        "half-sections"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "quadrics-low-rank",
      "title": "Only finitely many low-rank surfaces",
      "statement": "If H³<r<h⁰(H) for some positive integer r, only finitely many integral surfaces have restriction-image dimension at most one.",
      "hypotheses": [
        "X/k proper integral of dimension three, k a field; H ample invertible.",
        "0<r, H³<r and r<h⁰(X,H)."
      ],
      "conclusion": "If H³<r<h⁰(H) for some positive integer r, only finitely many integral surfaces have restriction-image dimension at most one.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "C"
      ],
      "family": "index2",
      "details": "For degree four, take r=5 because h⁰(H)=6. This finiteness statement alone does not rule out fixed divisors.",
      "leanDeclarations": [
        "FanoThreefolds.finite_lowRank_integralSurfaces"
      ],
      "evidence": [
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        }
      ],
      "caveats": [],
      "dependencies": [],
      "alternativeDependencies": []
    },
    {
      "id": "quadrics-no-fixed",
      "title": "No fixed divisor in degree four",
      "statement": "For intrinsic degree-four data, every integral closed surface sees a nonzero H-section; the complete |H| has no fixed prime divisor.",
      "hypotheses": [
        "X is a smooth projective integral threefold over an algebraically closed field k of characteristic zero.",
        "Statements are intended at arbitrary Lean universe u unless this node explicitly restricts to ℂ.",
        "H is an actual ample invertible sheaf on X, with an isomorphism ω_X⁻¹ ≅ H⊗H.",
        "H³ = 4. No Picard-number or primitive-generator hypothesis is assumed."
      ],
      "conclusion": "For intrinsic degree-four data, every integral closed surface sees a nonzero H-section; the complete |H| has no fixed prime divisor.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "C"
      ],
      "family": "index2",
      "details": "A hypothetical fixed part B with residual system M forces H²B=1, H·B·M=2 and H·M²=1. Finite avoidance gives a residual Cartier surface whose positive component intersections sum to one, so it is integral with multiplicity one. Restriction to a curve bounds its residual sections by three, whereas the six sections on X lose at most one on restriction. This contradiction removes the fixed part.",
      "leanDeclarations": [
        "FanoThreefolds.quadrics_fixedPart_eq_top",
        "FanoThreefolds.quadricsNoFixedDivisor",
        "FanoThreefolds.residualSurface_sections_le_three"
      ],
      "evidence": [
        {
          "label": "Project source and documentation records retained locally.",
          "kind": "source"
        },
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        }
      ],
      "caveats": [],
      "dependencies": [
        "quadrics-counts",
        "quadrics-low-rank"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "quadrics-regular-cuts",
      "title": "Regular degree-four curves and restriction",
      "statement": "Any successive regular pair of H-sections cuts a proper curve with scalar constants, genus one, trivial dualizing sheaf and H-degree four; its H-sections lift to X.",
      "hypotheses": [
        "X is a smooth projective integral threefold over an algebraically closed field k of characteristic zero.",
        "Statements are intended at arbitrary Lean universe u unless this node explicitly restricts to ℂ.",
        "H is an actual ample invertible sheaf on X, with an isomorphism ω_X⁻¹ ≅ H⊗H.",
        "H³ = 4. No Picard-number or primitive-generator hypothesis is assumed.",
        "A nonzero first section and a second section regular on its actual Cartier divisor are supplied."
      ],
      "conclusion": "Any successive regular pair of H-sections cuts a proper curve with scalar constants, genus one, trivial dualizing sheaf and H-degree four; its H-sections lift to X.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "C"
      ],
      "family": "index2",
      "details": "Two actual Cartier exact sequences compute cohomology, genus and degree and give surjective restrictions. Adjunction gives the trivial dualizing sheaf. The statements allow a singular intermediate surface and a reducible or nonreduced curve. The global-generation proof constructs a regular pair using the no-fixed-divisor theorem; this box states the conditional curve calculation.",
      "leanDeclarations": [
        "FanoThreefolds.quadricsRegularSectionCurve",
        "FanoThreefolds.quadricsRegularPairRestriction",
        "FanoThreefolds.regularPairDualizingTrivial"
      ],
      "evidence": [
        {
          "label": "Project source and documentation records retained locally.",
          "kind": "source"
        },
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        }
      ],
      "caveats": [],
      "dependencies": [
        "half-euler",
        "half-sections"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "quadrics-generation",
      "title": "Degree-four H is globally generated",
      "statement": "The actual global sections of H generate every stalk of the given H on the original degree-four threefold X.",
      "hypotheses": [
        "X is a smooth projective integral threefold over an algebraically closed field k of characteristic zero.",
        "Statements are intended at arbitrary Lean universe u unless this node explicitly restricts to ℂ.",
        "H is an actual ample invertible sheaf on X, with an isomorphism ω_X⁻¹ ≅ H⊗H.",
        "H³ = 4. No Picard-number or primitive-generator hypothesis is assumed."
      ],
      "conclusion": "The actual global sections of H generate every stalk of the given H on the original degree-four threefold X.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "C"
      ],
      "family": "index2",
      "details": "No fixed divisor allows finite avoidance to choose a regular pair. Degree-four genus-one curve separation supplies generation on the curve; surjective restriction and the defining sections lift it to the surface and then to X. The proof does not replace X by a blowup.",
      "leanDeclarations": [
        "FanoThreefolds.quadricsRegularPair_separates",
        "FanoThreefolds.quadricsGlobalGeneration"
      ],
      "evidence": [
        {
          "label": "Project source and documentation records retained locally.",
          "kind": "source"
        },
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        }
      ],
      "caveats": [],
      "dependencies": [
        "quadrics-no-fixed",
        "quadrics-counts",
        "quadrics-regular-cuts",
        "curve-separation"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "quadrics-separation",
      "title": "Degree-four H separates length two",
      "statement": "The polarization H on the original degree-four threefold separates every length-two closed subscheme, including tangent double points.",
      "hypotheses": [
        "X is a smooth projective integral threefold over an algebraically closed field k of characteristic zero.",
        "Statements are intended at arbitrary Lean universe u unless this node explicitly restricts to ℂ.",
        "H is an actual ample invertible sheaf on X, with an isomorphism ω_X⁻¹ ≅ H⊗H.",
        "H³ = 4. No Picard-number or primitive-generator hypothesis is assumed."
      ],
      "conclusion": "The polarization H on the original degree-four threefold separates every length-two closed subscheme, including tangent double points.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "C"
      ],
      "family": "index2",
      "details": "If restriction to a length-two test failed, its section kernel would be large. Global generation and finite avoidance produce a regular pair through that test. Separation on the actual genus-one section curve, and surjective restriction back to X, contradict failure.",
      "leanDeclarations": [
        "FanoThreefolds.quadricsSeparation"
      ],
      "evidence": [
        {
          "label": "Project source and documentation records retained locally.",
          "kind": "source"
        },
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        }
      ],
      "caveats": [],
      "dependencies": [
        "quadrics-generation",
        "quadrics-counts",
        "quadrics-regular-cuts",
        "curve-separation"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "quadrics-embedding",
      "title": "Complete |H| embeds X into ℙ⁵",
      "statement": "The six-dimensional complete H-system gives an over-k closed immersion X→ℙ⁵ with O(1) pulling back to H and a bijection on spaces of linear sections.",
      "hypotheses": [
        "X is a smooth projective integral threefold over an algebraically closed field k of characteristic zero.",
        "Statements are intended at arbitrary Lean universe u unless this node explicitly restricts to ℂ.",
        "H is an actual ample invertible sheaf on X, with an isomorphism ω_X⁻¹ ≅ H⊗H.",
        "H³ = 4. No Picard-number or primitive-generator hypothesis is assumed."
      ],
      "conclusion": "The six-dimensional complete H-system gives an over-k closed immersion X→ℙ⁵ with O(1) pulling back to H and a bijection on spaces of linear sections.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "C"
      ],
      "family": "index2",
      "details": "A basis of the actual section space and length-two separation yield a closed immersion. The proof transports the projective-space presentation to polynomial projective five-space and verifies that the entire space of ambient linear forms restricts bijectively.",
      "leanDeclarations": [
        "FanoThreefolds.quadricsEmbedding_of_degreeTwo"
      ],
      "evidence": [
        {
          "label": "Project source and documentation records retained locally.",
          "kind": "source"
        },
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        }
      ],
      "caveats": [],
      "dependencies": [
        "quadrics-counts",
        "quadrics-separation"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "quadrics-equations",
      "title": "Two independent equations for a supplied map",
      "statement": "A supplied H-polarized map X→ℙ⁵ has two linearly independent quadratic equations in its scheme-theoretic kernel.",
      "hypotheses": [
        "X is a smooth projective integral threefold over an algebraically closed field k of characteristic zero.",
        "Statements are intended at arbitrary Lean universe u unless this node explicitly restricts to ℂ.",
        "H is an actual ample invertible sheaf on X, with an isomorphism ω_X⁻¹ ≅ H⊗H.",
        "H³ = 4. No Picard-number or primitive-generator hypothesis is assumed.",
        "A morphism to ℙ⁵ is supplied together with the actual hyperplane pullback isomorphism."
      ],
      "conclusion": "A supplied H-polarized map X→ℙ⁵ has two linearly independent quadratic equations in its scheme-theoretic kernel.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "C"
      ],
      "family": "index2",
      "details": "See the exact statement and evidence; this box is a mathematical summary.",
      "leanDeclarations": [
        "FanoThreefolds.degreeFour_two_equations_of_polarized_map",
        "FanoThreefolds.exists_two_quadric_equations"
      ],
      "evidence": [
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        }
      ],
      "caveats": [
        "Does not construct the map, prove it is an embedding, show the two equations are regular, or identify the full ideal."
      ],
      "dependencies": [
        "quadrics-counts"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "quadrics-ideal",
      "title": "Regular equations generate the whole ideal",
      "statement": "The two independent quadratic relations of the intrinsic closed embedding form a regular sequence and generate its whole scheme-theoretic image ideal.",
      "hypotheses": [
        "X is a smooth projective integral threefold over an algebraically closed field k of characteristic zero.",
        "Statements are intended at arbitrary Lean universe u unless this node explicitly restricts to ℂ.",
        "H is an actual ample invertible sheaf on X, with an isomorphism ω_X⁻¹ ≅ H⊗H.",
        "H³ = 4. No Picard-number or primitive-generator hypothesis is assumed.",
        "The complete H-system is embedded in ℙ⁵."
      ],
      "conclusion": "The two independent quadratic relations of the intrinsic closed embedding form a regular sequence and generate its whole scheme-theoretic image ideal.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "C"
      ],
      "family": "index2",
      "details": "The image is integral and linearly nondegenerate, which makes the independent quadrics a regular sequence. Successive actual Cartier cuts compute the common zero scheme’s Hilbert polynomial. Equality with the embedded threefold’s polynomial, followed by Serre vanishing and generation for the coherent ideal, proves that ideal is zero and hence identifies the full image.",
      "leanDeclarations": [
        "FanoThreefolds.quadrics_regular_of_nondegenerate_image",
        "FanoThreefolds.quadrics_iterated_hilbert",
        "FanoThreefolds.quadrics_ideal_eq_of_hilbert",
        "FanoThreefolds.degreeFour_image_ideal_of_polarized_closedImmersion"
      ],
      "evidence": [
        {
          "label": "Project source and documentation records retained locally.",
          "kind": "source"
        },
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        }
      ],
      "caveats": [],
      "dependencies": [
        "quadrics-embedding",
        "quadrics-equations",
        "quadrics-cartier",
        "half-euler"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "quadrics-recognition",
      "title": "Intrinsic recognition as two quadrics",
      "statement": "Ample H with ω_X⁻¹≅H² and H³=4 has six sections, is very ample, and gives the original X as a smooth scheme-theoretic intersection of two quadrics in ℙ⁵ by its complete system.",
      "hypotheses": [
        "X is a smooth projective integral threefold over an algebraically closed field k of characteristic zero.",
        "Statements are intended at arbitrary Lean universe u unless this node explicitly restricts to ℂ.",
        "H is an actual ample invertible sheaf on X, with an isomorphism ω_X⁻¹ ≅ H⊗H.",
        "H³ = 4. No Picard-number or primitive-generator hypothesis is assumed."
      ],
      "conclusion": "Ample H with ω_X⁻¹≅H² and H³=4 has six sections, is very ample, and gives the original X as a smooth scheme-theoretic intersection of two quadrics in ℙ⁵ by its complete system.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "B",
        "C"
      ],
      "family": "index2",
      "details": "The verified endpoint combines length-two separation, the complete-system embedding, regularity of its two quadratic equations and equality of the image ideal. It holds over the original algebraically closed characteristic-zero field at arbitrary universe; neither ρ=1 nor primitive H is assumed.",
      "leanDeclarations": [
        "FanoThreefolds.intrinsicTwoQuadricsRecognitionStatement_proved"
      ],
      "evidence": [
        {
          "label": "Project source and documentation records retained locally.",
          "kind": "source"
        },
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        }
      ],
      "caveats": [
        "This is the geometric model theorem. Connectedness of a parameter family and classification up to deformation remain separate obligations."
      ],
      "dependencies": [
        "quadrics-embedding",
        "quadrics-ideal"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "quadrics-cancellation",
      "title": "Regular polynomial pair: cancellation",
      "statement": "If F,G form a regular sequence, multiplication by G modulo F remains injective after the required localizations and dehomogenizations.",
      "hypotheses": [
        "Any coefficient field k; homogeneous quadrics F,G in six variables form a regular sequence."
      ],
      "conclusion": "If F,G form a regular sequence, multiplication by G modulo F remains injective after the required localizations and dehomogenizations.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "D"
      ],
      "family": "index2",
      "details": "Algebraic support for the actual Cartier construction, valid even when the first quadric is singular.",
      "leanDeclarations": [
        "FanoThreefolds.quadrics_pair_cancel",
        "FanoThreefolds.quadrics_dehom_cancel"
      ],
      "evidence": [
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        }
      ],
      "caveats": [],
      "dependencies": [],
      "alternativeDependencies": []
    },
    {
      "id": "quadrics-chart",
      "title": "Second equation is regular on every actual chart",
      "statement": "On each standard affine chart of the first-quadric subscheme, multiplication by the restricted second equation has trivial kernel.",
      "hypotheses": [
        "Any field k, arbitrary universe u; F,G are a regular pair of quadrics in six variables."
      ],
      "conclusion": "On each standard affine chart of the first-quadric subscheme, multiplication by the restricted second equation has trivial kernel.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "D"
      ],
      "family": "index2",
      "details": "Earlier verified input at adf1a91. Public named and expanded arbitrary-universe tests and separate direct replay both passed, with exactly the three standard axioms. This chartwise regularity theorem now supports the completed global second Cartier-cut proof.",
      "leanDeclarations": [
        "FanoThreefolds.quadrics_second_chart_regular"
      ],
      "evidence": [
        {
          "label": "Project source and documentation records retained locally.",
          "kind": "source"
        },
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        }
      ],
      "caveats": [],
      "dependencies": [
        "quadrics-cancellation"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "quadrics-cartier",
      "title": "Global second Cartier cut",
      "statement": "For a regular polynomial pair F,G, the restriction of G to the actual first-quadric subscheme V(F) is a regular section of O(2), and its zero scheme is an effective Cartier divisor giving V(F,G).",
      "hypotheses": [
        "k is any field; arbitrary universe u.",
        "F,G are homogeneous quadrics in six variables forming a regular sequence; no smoothness of V(F) is assumed."
      ],
      "conclusion": "For a regular polynomial pair F,G, the restriction of G to the actual first-quadric subscheme V(F) is a regular section of O(2), and its zero scheme is an effective Cartier divisor giving V(F,G).",
      "status": "verified",
      "origin": "project",
      "panels": [
        "D"
      ],
      "family": "index2",
      "details": "The verified chartwise multiplication-injectivity result glues through the affine-local Cartier criterion. Pullback of the second zero-scheme ideal identifies the restricted section, and the composite immersion has kernel equal to the sum of the two original ideals.",
      "leanDeclarations": [
        "FanoThreefolds.quadrics_second_cartier",
        "FanoThreefolds.quadrics_second_regular",
        "FanoThreefolds.quadrics_composite_kernel"
      ],
      "evidence": [
        {
          "label": "Project source and documentation records retained locally.",
          "kind": "source"
        },
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        }
      ],
      "caveats": [],
      "dependencies": [
        "quadrics-chart"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "quadrics-geometry",
      "title": "Supplied intersection: geometry and sections",
      "statement": "The supplied smooth regular intersection has dimension three, is projective and integral, has scalar global constants and six hyperplane sections.",
      "hypotheses": [
        "k is any field; arbitrary Lean universe u.",
        "The supplied smooth X is closed-immersed in polynomial ℙ⁵_k with image ideal (F)+(G), where F,G are a regular pair of homogeneous quadrics in six variables.",
        "H is the restricted O(1). The first quadric is not assumed smooth."
      ],
      "conclusion": "The supplied smooth regular intersection has dimension three, is projective and integral, has scalar global constants and six hyperplane sections.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "D"
      ],
      "family": "index2",
      "details": "The given immersion is identified with the iterated Cartier presentation. Each cut lowers relative dimension by one. The Cartier cohomology sequences give one-dimensional constants and six sections of the restricted hyperplane; connectedness and smoothness then give integrality. The geometric and section-rank helpers work over any field.",
      "leanDeclarations": [
        "FanoThreefolds.quadrics_exists_iterated_presentation",
        "FanoThreefolds.quadrics_supplied_section_ranks",
        "FanoThreefolds.quadrics_supplied_connected",
        "FanoThreefolds.quadrics_supplied_geometry"
      ],
      "evidence": [
        {
          "label": "Project source and documentation records retained locally.",
          "kind": "source"
        },
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        }
      ],
      "caveats": [],
      "dependencies": [
        "quadrics-cartier"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "quadrics-adjunction",
      "title": "Adjunction: −K=2H for two quadrics",
      "statement": "On the supplied smooth regular intersection, ω_X≅O_X(−2); consequently ω_X⁻¹≅H² and both H and −K_X are ample.",
      "hypotheses": [
        "k is an algebraically closed field of characteristic zero; arbitrary Lean universe u.",
        "The supplied smooth X is closed-immersed in polynomial ℙ⁵_k with image ideal (F)+(G), where F,G are a regular pair of homogeneous quadrics in six variables.",
        "H is the restricted O(1). The first quadric is not assumed smooth."
      ],
      "conclusion": "On the supplied smooth regular intersection, ω_X≅O_X(−2); consequently ω_X⁻¹≅H² and both H and −K_X are ample.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "D"
      ],
      "family": "index2",
      "details": "Take the determinant of the conormal sequence of the complete intersection and compare it with the actual third relative forms on the supplied X. The argument allows a singular first quadric. The canonical-twist helper itself works over any field; the complete public invariant package is stated over algebraically closed characteristic-zero fields.",
      "leanDeclarations": [
        "FanoThreefolds.quadrics_iterated_conormal_determinant",
        "FanoThreefolds.quadrics_supplied_canonicalTwist",
        "FanoThreefolds.quadrics_supplied_polarization_cubes"
      ],
      "evidence": [
        {
          "label": "Project source and documentation records retained locally.",
          "kind": "source"
        },
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        }
      ],
      "caveats": [],
      "dependencies": [
        "quadrics-cartier",
        "quadrics-geometry"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "quadrics-degree",
      "title": "Two-quadric degrees: 4 and 32",
      "statement": "For the supplied smooth two-quadric intersection, the actual numerical intersection pairing gives H³=4 and (−K_X)³=32.",
      "hypotheses": [
        "k is an algebraically closed field of characteristic zero; arbitrary Lean universe u.",
        "The supplied smooth X is closed-immersed in polynomial ℙ⁵_k with image ideal (F)+(G), where F,G are a regular pair of homogeneous quadrics in six variables.",
        "H is the restricted O(1). The first quadric is not assumed smooth."
      ],
      "conclusion": "For the supplied smooth two-quadric intersection, the actual numerical intersection pairing gives H³=4 and (−K_X)³=32.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "D"
      ],
      "family": "index2",
      "details": "The section computation gives h⁰(H)=6. Applying the verified half-anticanonical formula h⁰(H)=H³+2 gives H³=4. Tensor-square scaling of the actual numerical pairing then gives (−K_X)³=8H³=32. The proof does not infer the degree merely from a formal product 2·2.",
      "leanDeclarations": [
        "FanoThreefolds.quadrics_supplied_polarization_cubes"
      ],
      "evidence": [
        {
          "label": "Project source and documentation records retained locally.",
          "kind": "source"
        },
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        }
      ],
      "caveats": [],
      "dependencies": [
        "quadrics-geometry",
        "quadrics-adjunction",
        "half-sections"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "quadrics-picard",
      "title": "Integral Picard generator on two quadrics",
      "statement": "For the supplied smooth two-quadric intersection, n↦n[H] is bijective ℤ→Pic(X); equivalently every invertible sheaf is a unique integral tensor power of H.",
      "hypotheses": [
        "k is an algebraically closed field of characteristic zero; arbitrary Lean universe u.",
        "The supplied smooth X is closed-immersed in polynomial ℙ⁵_k with image ideal (F)+(G), where F,G are a regular pair of homogeneous quadrics in six variables.",
        "H is the restricted O(1). The first quadric is not assumed smooth."
      ],
      "conclusion": "For the supplied smooth two-quadric intersection, n↦n[H] is bijective ℤ→Pic(X); equivalently every invertible sheaf is a unique integral tensor power of H.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "D"
      ],
      "family": "index2",
      "details": "Formal Picard lifting and algebraization extend classes across both cuts. The complement of a suitable neighborhood on the first quadric consists of finitely many closed points. Their four-dimensional complete-intersection stalks have punctured spectra with trivial Picard group, so finite induction fills the punctures. Ambient Picard generation gives surjectivity, and pairing with H² with H³=4 gives injectivity. The first quadric need not be smooth.",
      "leanDeclarations": [
        "FanoThreefolds.quadrics_picard_lift_tower",
        "FanoThreefolds.quadrics_picard_extend_algebraization",
        "FanoThreefolds.quadrics_picard_fill_punctures",
        "FanoThreefolds.quadrics_supplied_picard_restriction",
        "FanoThreefolds.quadrics_supplied_picard"
      ],
      "evidence": [
        {
          "label": "Project source and documentation records retained locally.",
          "kind": "source"
        },
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        }
      ],
      "caveats": [
        "The integral Picard result is proved for the supplied smooth model. It does not establish the general reverse implication ρ=1 ⇒ Pic(X)=ℤ for all Fano threefolds."
      ],
      "dependencies": [
        "quadrics-geometry",
        "quadrics-degree",
        "algebraization"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "quadrics-index-rho",
      "title": "Exact index two and numerical ρ=1",
      "statement": "The supplied smooth intersection has exact Fano index two and conventional numerical Picard number one.",
      "hypotheses": [
        "k is an algebraically closed field of characteristic zero; arbitrary Lean universe u.",
        "The supplied smooth X is closed-immersed in polynomial ℙ⁵_k with image ideal (F)+(G), where F,G are a regular pair of homogeneous quadrics in six variables.",
        "H is the restricted O(1). The first quadric is not assumed smooth."
      ],
      "conclusion": "The supplied smooth intersection has exact Fano index two and conventional numerical Picard number one.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "D"
      ],
      "family": "index2",
      "details": "The maximal-root argument is independent of Picard generation: a positive anticanonical tensor-root exponent r satisfies r³∣32, so r≤2, and H realizes r=2. Separately, the ample integral Picard generator and a positive proper curve identify the numerical one-cycle quotient with a one-dimensional real space.",
      "leanDeclarations": [
        "FanoThreefolds.quadrics_supplied_index",
        "FanoThreefolds.quadrics_supplied_picard"
      ],
      "evidence": [
        {
          "label": "Project source and documentation records retained locally.",
          "kind": "source"
        },
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        }
      ],
      "caveats": [],
      "dependencies": [
        "quadrics-adjunction",
        "quadrics-degree",
        "quadrics-picard",
        "picard-numerical"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "quadrics-construction",
      "title": "Supplied two quadrics → complete Fano package",
      "statement": "Every supplied smooth regular intersection of two quadrics in ℙ⁵ is a rank-one Fano threefold of exact index two, with Pic(X)=ℤ[H], H³=4 and (−K_X)³=32.",
      "hypotheses": [
        "k is an algebraically closed field of characteristic zero; arbitrary Lean universe u.",
        "The supplied smooth X is closed-immersed in polynomial ℙ⁵_k with image ideal (F)+(G), where F,G are a regular pair of homogeneous quadrics in six variables.",
        "H is the restricted O(1). The first quadric is not assumed smooth."
      ],
      "conclusion": "Every supplied smooth regular intersection of two quadrics in ℙ⁵ is a rank-one Fano threefold of exact index two, with Pic(X)=ℤ[H], H³=4 and (−K_X)³=32.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "B",
        "D"
      ],
      "family": "index2",
      "details": "The final public endpoint includes the supplied scheme’s projectivity, smoothness, integrality, dimension, actual canonical and anticanonical isomorphisms, ampleness, numerical cubes, Picard bijection, numerical ρ=1 and maximal positive tensor-root exponent. Named and independently expanded arbitrary-universe checks passed on the final import with matching direct replay.",
      "leanDeclarations": [
        "FanoThreefolds.smoothTwoQuadricsStatement_proved"
      ],
      "evidence": [
        {
          "label": "Project source and documentation records retained locally.",
          "kind": "source"
        },
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        }
      ],
      "caveats": [
        "This proves supplied-model invariants, not connectedness or uniqueness of a deformation family."
      ],
      "dependencies": [
        "quadrics-geometry",
        "quadrics-adjunction",
        "quadrics-degree",
        "quadrics-index-rho"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "quadrics-existence",
      "title": "An explicit smooth two-quadric model exists",
      "statement": "Over every algebraically closed characteristic-zero field, there is a regular pair of quadrics in ℙ⁵ whose simultaneous zero scheme is nonempty and smooth.",
      "hypotheses": [
        "k is algebraically closed of characteristic zero; arbitrary Lean universe u."
      ],
      "conclusion": "Over every algebraically closed characteristic-zero field, there is a regular pair of quadrics in ℙ⁵ whose simultaneous zero scheme is nonempty and smooth.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "D",
        "F"
      ],
      "family": "index2",
      "details": "Take F=∑ᵢ₌₀⁵xᵢ² and G=∑ᵢ₌₀⁵i·xᵢ². Their coefficients are distinct in characteristic zero. The proof establishes polynomial regularity, checks a surviving two-by-two Jacobian minor at each prime on every standard affine chart, and identifies these charts with the actual projective intersection. Connectedness supplies nonemptiness.",
      "leanDeclarations": [
        "FanoThreefolds.diagonalQuadric_example_regular",
        "FanoThreefolds.quadrics_smooth_of_chart_quotients",
        "FanoThreefolds.smoothTwoQuadricsExistenceStatement_proved"
      ],
      "evidence": [
        {
          "label": "Project source and documentation records retained locally.",
          "kind": "source"
        },
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        }
      ],
      "caveats": [
        "This certifies an explicit example over each allowed field. A smooth parameter-space family, its connectedness and its deformation-equivalence certificate have not been proved by this endpoint."
      ],
      "dependencies": [
        "quadrics-cartier"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "d1-construction",
      "title": "Weighted sextic: invariants",
      "statement": "A sextic hypersurface in ℙ(1,1,1,2,3) has −K=2H, H³=1, Pic=ℤ[H] and exact index two with ρ=1.",
      "hypotheses": [
        "Ground field ℂ; quasismooth well-formed weighted model with smooth threefold and invertible restricted O(1)."
      ],
      "conclusion": "A sextic hypersurface in ℙ(1,1,1,2,3) has −K=2H, H³=1, Pic=ℤ[H] and exact index two with ρ=1.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "B"
      ],
      "family": "index2",
      "details": "Verified and exported by the main FanoThreefolds library at 7ff5b2f0b429f4dba0aac34ca1c8932215988995. The exact SuppliedWeightedSexticStatement applies to the actual supplied quotient Proj over the original algebraically closed characteristic-zero field at arbitrary universe. Its SexticAdmissible hypothesis is smoothness and nonzero coefficients of the weight-two cube and weight-three square. It proves projectivity, integrality and dimension three; invertibility of the restricted O(1), canonical and anticanonical sheaves; canonical sheaf O(-2), anticanonical sheaf H tensor H, ampleness, H cubed equal to 1 and anticanonical cube 8, integral Picard group generated freely by H, numerical Picard number one and exact Fano index two. These invariants are conclusions, not additional formal assumptions. The public build, named and independently expanded type checks, normal axiom audit and separate direct Lean replay passed with matching standard-only transitive axiom reports. The original proposition and source hashes are preserved.",
      "leanDeclarations": [
        "FanoThreefolds.PanelB.DegreeOne.suppliedWeightedSexticStatement_proved"
      ],
      "evidence": [
        {
          "label": "Project source and documentation records retained locally.",
          "kind": "source"
        },
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        },
        {
          "label": "Iskovskikh–Prokhorov, Fano Varieties (1999)",
          "url": "https://link.springer.com/book/9783540614685",
          "kind": "literature"
        }
      ],
      "caveats": [
        "The formal endpoint uses SexticAdmissible: smoothness and the two specified nonzero axis coefficients; the original diagram statement and hypotheses are retained.",
        "The original field, universe, actual scheme and supplied polarization are preserved. Restricted O(1) invertibility and the invariant package are conclusions of the formal theorem.",
        "Supplied-model invariants do not alone prove existence, connectedness or deformation-family identification. The separate verified d1-existence node supplies the example and coefficient open."
      ],
      "dependencies": [],
      "alternativeDependencies": []
    },
    {
      "id": "d1-integral-members",
      "title": "Degree one: every nonzero member is integral",
      "statement": "If −K_X ≅ H⊗H and H³=1, every nonzero section of the ample invertible H has an integral full zero scheme.",
      "hypotheses": [
        "X is a smooth projective integral threefold over an algebraically closed field k of characteristic zero.",
        "The statement holds at arbitrary Lean universe u over the original field.",
        "H is the actual supplied ample invertible sheaf, with ω_X⁻¹ ≅ H⊗H and H³=1.",
        "The section t of H is nonzero."
      ],
      "conclusion": "The actual closed zero scheme of t is irreducible and reduced.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "B"
      ],
      "family": "index2",
      "details": "The actual Cartier member has degree one. Positive component degrees and generic multiplicities force one component; the prime-divisor power comparison then forces multiplicity one. The public normal audit, independent expanded types and separate direct Lean replay passed, with seven matching standard-only transitive axiom reports.",
      "leanDeclarations": [
        "FanoThreefolds.PanelB.DegreeOne.integralMemberStatement_proved"
      ],
      "evidence": [
        {
          "label": "Project source and documentation records retained locally.",
          "kind": "source"
        },
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        }
      ],
      "caveats": [
        "No Picard-generator, global-generation or supplied-model hypothesis is added.",
        "The full scheme structure is proved integral. This is a surface-member theorem. Separate main-library results now prove an integral genus-one regular pair and full polarized weighted-sextic recognition under its stated Picard-generator hypotheses."
      ],
      "dependencies": [],
      "alternativeDependencies": []
    },
    {
      "id": "d1-regular-pair",
      "title": "Degree one: integral genus-one regular pair",
      "statement": "If −K_X ≅ H⊗H and H³=1, there are two successive nonzero regular sections with integral full zero schemes D and C. The second section lifts from a global section of H on X, and C has dimension one, h⁰(C,O_C)=h¹(C,O_C)=1, genus one and H-degree one.",
      "hypotheses": [
        "X is a smooth projective integral threefold over an algebraically closed field k of characteristic zero.",
        "The statement holds over the original field at arbitrary Lean universe u.",
        "H is the actual supplied ample invertible sheaf, with ω_X⁻¹ ≅ H⊗H and H³=1."
      ],
      "conclusion": "There are a nonzero regular section t of H with integral full zero scheme D, and a nonzero regular section z of H|D, lifted from an actual global H section on X, with integral full zero scheme C. The integral curve C has dimension one, h⁰(C,O_C)=h¹(C,O_C)=1 over k, genus one and degree deg(H|C)=1.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "B"
      ],
      "family": "index2",
      "details": "Verified in an isolated checkout at 11:31:03 UTC on 28 November 2026. Fresh Target, Proof and Audit builds and a separate direct Lean replay all exited successfully. The named theorem and independent expanded type agree; five matching transitive axiom reports use only propext, Classical.choice and Quot.sound. The receipt preserves 152 frozen files and eleven dependency pins. The theorem is now integrated and publicly verified at main-library checkpoint 7625fbd, under the combined 26-report normal and separate-direct production audit.",
      "leanDeclarations": [
        "FanoThreefolds.DegreeOneResume.exists_degreeOne_integral_regular_pair",
        "FanoThreefolds.PanelB.DegreeOne.regularPairStatement_proved"
      ],
      "evidence": [
        {
          "label": "Project source and documentation records retained locally.",
          "kind": "source"
        },
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        }
      ],
      "caveats": [
        "Integrated and publicly verified at main-library checkpoint 7625fbd. The combined normal and separate-direct production audit preserves the exact endpoint and its field, universe and polarization hypotheses.",
        "No Picard-generator or global-generation premise is added. Both full zero schemes are integral; the theorem does not assert that the curve is smooth.",
        "This regular-pair theorem does not provide the weighted-sextic presentation, supplied-model invariants, existence locus or deformation-family classification."
      ],
      "dependencies": [
        "d1-integral-members"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "d1-recognition",
      "title": "Weighted sextic: recognise every input",
      "statement": "Every primitive index-two rank-one Fano of degree 1 is isomorphic, with polarization, to a sextic hypersurface in ℙ(1,1,1,2,3).",
      "hypotheses": [
        "X is a smooth projective integral threefold over an algebraically closed field k of characteristic zero.",
        "Statements are intended at arbitrary Lean universe u unless this node explicitly restricts to ℂ.",
        "The conventional numerical Picard number ρ(X) is one.",
        "Pic(X)=ℤ[H], with H primitive and ample; −K_X = rH.",
        "r=2 and H³=1.",
        "X is Fano: its actual anticanonical invertible sheaf ω_X⁻¹ is ample."
      ],
      "conclusion": "Every primitive index-two rank-one Fano of degree 1 is isomorphic, with polarization, to a sextic hypersurface in ℙ(1,1,1,2,3).",
      "status": "verified",
      "origin": "project",
      "panels": [
        "B"
      ],
      "family": "index2",
      "details": "The complete accepted intrinsic recognition theorem was verified in an isolated checkout at 23:22:46 UTC on 28 November 2026. Over the original algebraically closed characteristic-zero field, at arbitrary universe u, it retains the supplied ample Picard generator H, the actual anticanonical isomorphism with H⊗H and H³=1. It proves h⁰(X,H)=3 and constructs an actual original-field polarized isomorphism to an admissible smooth sextic in five variables of weights 1,1,1,2,3, including the nonzero weight-two cube and weight-three square coefficients. All twelve proof modules have matching source hashes; fresh Target, Proof and Audit builds and separate direct Lean replay passed, with ten matching standard-only transitive axiom reports, 165 preserved baseline files and eleven dependency pins. The earlier regular-pair and actual all-degree section-ring restriction theorems remain verified prerequisites. Canonical main-library integration and production export verification are accepted at 7625fbd, with 25 type ascriptions and 26 matching standard-only axiom reports across the four integrated milestones.",
      "leanDeclarations": [
        "FanoThreefolds.PanelB.DegreeOne.intrinsicDegreeOneRecognitionStatement_proved",
        "FanoThreefolds.PanelB.DegreeOne.regularPairStatement_proved",
        "FanoThreefolds.PanelB.DegreeOne.sectionRingStatement_proved"
      ],
      "evidence": [
        {
          "label": "Project source and documentation records retained locally.",
          "kind": "source"
        },
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        },
        {
          "label": "Iskovskikh–Prokhorov, Fano Varieties (1999)",
          "url": "https://link.springer.com/book/9783540614685",
          "kind": "literature"
        }
      ],
      "caveats": [
        "Integrated and publicly verified at main-library checkpoint 7625fbd. The combined normal and separate-direct production audit preserves the exact endpoint and its field, universe and polarization hypotheses.",
        "The full recognition theorem uses the stated Picard-generator hypothesis and retains the actual polarization over the original field and universe.",
        "The supplied weighted-sextic invariant package, explicit example and parameter open are separate theorems, now verified in d1-construction and d1-existence. No deformation classification is asserted."
      ],
      "dependencies": [
        "d1-integral-members",
        "d1-regular-pair"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "d1-existence",
      "title": "Weighted sextic: nonempty family",
      "statement": "The admissible weighted sextic parameter space has a nonempty locus of smooth models with the asserted invariants.",
      "hypotheses": [
        "Ground field ℂ; the admissibility and smoothness conditions in the construction theorem."
      ],
      "conclusion": "The admissible weighted sextic parameter space has a nonempty locus of smooth models with the asserted invariants.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "B",
        "F"
      ],
      "family": "index2",
      "details": "Verified and exported by the main FanoThreefolds library at 7ff5b2f0b429f4dba0aac34ca1c8932215988995. WeightedSexticExampleStatement gives the explicit Fermat equation x0^6 + x1^6 + x2^6 + x3^3 + x4^2, with admissibility, an inhabited weighted quotient Proj and the full supplied-model invariants. WeightedSexticParameterOpenStatement constructs the actual universal weighted sextic and a nonempty open in its full affine coefficient scheme over the original algebraically closed characteristic-zero field at arbitrary universe. The open contains a ground-field coefficient tuple, every residue-field fibre over it is smooth, and a ground-field coefficient tuple belongs exactly when its specialization is SexticAdmissible. Every admissible ground-field specialization has the invariant package from d1-construction. The public build, named and independently expanded type checks, normal axiom audit and separate direct Lean replay passed with matching standard-only transitive axiom reports. The unchanged statement does not assert connectedness or deformation-family identification.",
      "leanDeclarations": [
        "FanoThreefolds.PanelB.DegreeOne.weightedSexticParameterOpenStatement_proved",
        "FanoThreefolds.PanelB.DegreeOne.weightedSexticExampleStatement_proved",
        "FanoThreefolds.PanelB.DegreeOne.suppliedWeightedSexticStatement_proved"
      ],
      "evidence": [
        {
          "label": "Project source and documentation records retained locally.",
          "kind": "source"
        },
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        },
        {
          "label": "De Biase–Fatighenti–Tanturri, Fano 3-folds from homogeneous vector bundles over Grassmannians",
          "url": "https://arxiv.org/abs/2009.13382",
          "kind": "literature"
        }
      ],
      "caveats": [
        "The actual universal coefficient scheme, open subset and original-field coefficient witness are part of the theorem; this is more than one isolated example.",
        "The original field and arbitrary universe are retained. Supplied-member invariants come from the separately verified d1-construction endpoint.",
        "Connectedness and identification with one deformation family remain separate obligations."
      ],
      "dependencies": [
        "d1-construction"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "d2-generation",
      "title": "Degree-two complete map is finite flat",
      "statement": "H has four independent global sections generating every stalk. Its complete system gives an over-k finite flat rank-two morphism X→ℙ³, pulling O(1) back to H and inducing a bijection on linear sections.",
      "hypotheses": [
        "Original algebraically closed field k of characteristic zero, at arbitrary Lean universe u.",
        "X is a smooth projective integral threefold; H is an ample invertible sheaf.",
        "The actual anticanonical sheaf is isomorphic to H⊗H and H³=2."
      ],
      "conclusion": "H has four independent global sections generating every stalk. Its complete system gives an over-k finite flat rank-two morphism X→ℙ³, pulling O(1) back to H and inducing a bijection on linear sections.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "B"
      ],
      "family": "index2",
      "details": "Hilbert numerics give four sections. Fixed/moving intersection positivity excludes a fixed divisor; length-one generation on actual degree-two genus-one section curves lifts to the original X. Properness and ampleness give finiteness; miracle flatness and the hyperplane cube give constant rank two. The public named and expanded map checks, 13 transitive axiom reports and separate direct replay passed.",
      "leanDeclarations": [
        "FanoThreefolds.doubleSolidSectionCount",
        "FanoThreefolds.doubleSolidNoFixedDivisor",
        "FanoThreefolds.doubleSolidGlobalGeneration",
        "FanoThreefolds.exists_completeDoubleSolidMap"
      ],
      "evidence": [
        {
          "label": "Project source and documentation records retained locally.",
          "kind": "source"
        },
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        }
      ],
      "caveats": [
        "This box records the complete finite flat rank-two map. Its actual quartic algebra and over-base native-cover identification are now verified in the separate recognition box."
      ],
      "dependencies": [
        "half-sections"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "d2-native-algebra",
      "title": "Native quartic cover: algebra and branch",
      "statement": "For a supplied homogeneous quartic F on ℙ³, the native double cover has the actual algebra O⊕O(−2), with multiplication prescribed by F on every open. For F≠0, its branch ideals agree with the quartic ideal; smoothness of the native cover implies smoothness of that branch.",
      "hypotheses": [
        "A field k at arbitrary Lean universe u and a supplied homogeneous quartic F on polynomial projective three-space.",
        "F is nonzero for branch-ideal agreement and the smooth-branch implication. The latter assumes that the native cover is smooth over k."
      ],
      "status": "verified",
      "origin": "project",
      "panels": [
        "B"
      ],
      "family": "index2",
      "details": "The even–odd chart decomposition is an isomorphism of actual algebras, including odd multiplication. The public audit checks both the named and independently expanded pushforward algebra, the branch-ideal comparison and the implication from a smooth cover to a smooth branch. Normal and separate direct checks agree on the 13 standard-three axiom reports.",
      "leanDeclarations": [
        "FanoThreefolds.quarticDoubleProjection_hasAlgebra",
        "FanoThreefolds.doubleSolid_quartic_branch_agreement",
        "FanoThreefolds.doubleSolid_branch_smooth_of_smooth"
      ],
      "evidence": [
        {
          "label": "Project source and documentation records retained locally.",
          "kind": "source"
        },
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        }
      ],
      "caveats": [
        "This any-field statement concerns the native cover of a supplied quartic. The separate intrinsic-recognition box now identifies the complete map over algebraically closed characteristic-zero fields.",
        "The implication from a smooth native cover to a smooth branch retains its stated smooth-cover hypothesis."
      ],
      "dependencies": [],
      "alternativeDependencies": [],
      "conclusion": "For a supplied homogeneous quartic F on ℙ³, the native double cover has the actual algebra O⊕O(−2), with multiplication prescribed by F on every open. For F≠0, its branch ideals agree with the quartic ideal; smoothness of the native cover implies smoothness of that branch."
    },
    {
      "id": "d2-fermat-example",
      "title": "Smooth Fermat branch, inhabited cover",
      "statement": "The Fermat quartic is nonzero; its actual branch in ℙ³ is smooth and inhabited, and its native double cover is inhabited.",
      "hypotheses": [
        "Original algebraically closed field k of characteristic zero, at arbitrary Lean universe u.",
        "Use the named Fermat quartic and its native double cover."
      ],
      "status": "verified",
      "origin": "project",
      "panels": [
        "B",
        "F"
      ],
      "family": "index2",
      "details": "The explicit Fermat endpoint passed its public named and expanded checks and separate direct Lean replay. Smoothness and nonemptiness are established for the actual quartic branch, and surjectivity supplies a point of the native cover.",
      "leanDeclarations": [
        "FanoThreefolds.fermatQuarticDoubleSolidExistenceStatement_proved"
      ],
      "evidence": [
        {
          "label": "Project source and documentation records retained locally.",
          "kind": "source"
        },
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        }
      ],
      "caveats": [
        "This narrower branch/inhabited-cover endpoint remains verified in its stated scope. The broader Fermat-cover invariant package is now verified in the separate explicit-example box.",
        "An inhabited example does not establish a connected parameter family or a single deformation class."
      ],
      "dependencies": [
        "d2-native-algebra"
      ],
      "alternativeDependencies": [],
      "conclusion": "The Fermat quartic is nonzero; its actual branch in ℙ³ is smooth and inhabited, and its native double cover is inhabited."
    },
    {
      "id": "d2-cover-algebra",
      "title": "Rank-two cover algebra and quartic branch",
      "statement": "Identify the actual finite flat cover algebra as O⊕O(−2), with multiplication determined by a smooth quartic branch section.",
      "hypotheses": [
        "Original algebraically closed field k of characteristic zero, at arbitrary Lean universe u.",
        "X is a smooth projective integral threefold; H is an ample invertible sheaf.",
        "The actual anticanonical sheaf is isomorphic to H⊗H and H³=2.",
        "A supplied complete-system finite degree-two map to ℙ³ as in the preceding node."
      ],
      "conclusion": "Identify the actual finite flat cover algebra as O⊕O(−2), with multiplication determined by a smooth quartic branch section.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "B"
      ],
      "family": "index2",
      "details": "The normalized trace splits the actual rank-two pushforward, identifies its trace-free line with O(−2), and constructs the nonzero homogeneous quartic multiplication. Relative-spectrum reconstruction gives an actual native-cover isomorphism over the original projective base. Smoothness of the original X gives smoothness of the scheme-theoretic branch. The named/expanded public audit and separate direct replay passed with 25 matching standard-three axiom reports.",
      "leanDeclarations": [
        "FanoThreefolds.quarticDoubleAlgebra_of_degreeTwoSections",
        "FanoThreefolds.quarticDoubleAlgebra_of_completeMap",
        "FanoThreefolds.quarticCoverIsoOfPushforwardAlgebra"
      ],
      "evidence": [
        {
          "label": "Project source and documentation records retained locally.",
          "kind": "source"
        },
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        }
      ],
      "caveats": [
        "The identification retains the actual algebra multiplication on opens and the map over the original field; an underlying-module splitting alone would not establish this result."
      ],
      "dependencies": [
        "d2-generation",
        "d2-native-algebra"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "d2-picard",
      "title": "Double-solid Picard and numerical invariants",
      "statement": "For the smooth quartic double cover, Pic(X)=ℤ[H] and the conventional numerical Picard number is one.",
      "hypotheses": [
        "Algebraically closed characteristic-zero field k at arbitrary universe.",
        "X is the smooth double cover of ℙ³ defined by a smooth quartic branch section; H is the pulled hyperplane."
      ],
      "conclusion": "For the smooth quartic double cover, Pic(X)=ℤ[H] and the conventional numerical Picard number is one.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "B"
      ],
      "family": "index2",
      "details": "An auxiliary ordinary quartic in ℙ⁴ and its actual fourth-root charts supply the Picard comparison. Ambient restriction and injective pullback/descent prove that H freely generates the integral Picard group of the native double solid. The numerical comparison gives ρ=1. The closing public named and independently expanded checks and separate direct Lean replay passed in 689.94 s and 301.71 s, with 26 matching axiom reports using only propext, Classical.choice and Quot.sound.",
      "leanDeclarations": [
        "FanoThreefolds.doubleSolid_cover_picard_generates",
        "FanoThreefolds.doubleSolid_picard_of_generates"
      ],
      "evidence": [
        {
          "label": "Project source and documentation records retained locally.",
          "kind": "source"
        },
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        }
      ],
      "caveats": [
        "This proves an integral Picard generator and the conventional numerical Picard number for every supplied smooth quartic cover in the stated scope; degree and volume alone would not establish these claims."
      ],
      "dependencies": [],
      "alternativeDependencies": []
    },
    {
      "id": "d2-construction",
      "title": "Quartic double solid: invariants",
      "statement": "A double cover of ℙ³ branched along a smooth quartic has −K=2H, H³=2, Pic=ℤ[H] and exact index two with ρ=1.",
      "hypotheses": [
        "Original algebraically closed characteristic-zero field k, at arbitrary Lean universe u.",
        "A smooth quartic branch surface in polynomial projective three-space; use the associated rank-two cover algebra O⊕O(−2)."
      ],
      "conclusion": "A double cover of ℙ³ branched along a smooth quartic has −K=2H, H³=2, Pic=ℤ[H] and exact index two with ρ=1.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "B"
      ],
      "family": "index2",
      "details": "Every native cover of a nonzero smooth quartic is a smooth projective integral threefold with ample H, actual canonical sheaf H^(−2), anticanonical H², H³=2 and (−K)³=16. The converse proves Pic(X)=ℤ[H], numerical ρ=1 and exact index two. The closing public named and independently expanded checks and separate direct Lean replay passed in 689.94 s and 301.71 s, with 26 matching axiom reports using only propext, Classical.choice and Quot.sound.",
      "leanDeclarations": [
        "FanoThreefolds.smoothQuarticDoubleSolidStatement_proved",
        "FanoThreefolds.doubleSolid_supplied_polarization_index"
      ],
      "evidence": [
        {
          "label": "Project source and documentation records retained locally.",
          "kind": "source"
        },
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        }
      ],
      "caveats": [
        "The full invariant package is verified over the original algebraically closed characteristic-zero field at arbitrary universe. Parameter-family connectedness and deformation classification remain separate."
      ],
      "dependencies": [
        "d2-native-algebra",
        "d2-picard"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "d2-recognition",
      "title": "Quartic double solid: recognise every input",
      "statement": "For the given degree-two half-anticanonical polarization, the complete system gives a finite flat double cover X→ℙ³ with algebra O⊕O(−2), defined by a smooth quartic branch section, and H is the pulled hyperplane.",
      "hypotheses": [
        "Original algebraically closed field k of characteristic zero, at arbitrary Lean universe u.",
        "X is a smooth projective integral threefold; H is an ample invertible sheaf.",
        "The actual anticanonical sheaf is isomorphic to H⊗H and H³=2."
      ],
      "conclusion": "For the given degree-two half-anticanonical polarization, the complete system gives a finite flat double cover X→ℙ³ with algebra O⊕O(−2), defined by a smooth quartic branch section, and H is the pulled hyperplane.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "B"
      ],
      "family": "index2",
      "details": "The original degree-two polarization constructs the complete finite flat rank-two map. Its actual pushforward algebra has quartic multiplication on O(−2), the quartic branch is smooth, and the isomorphism to the native cover commutes with projection over ℙ³. No numerical Picard-rank or pre-existing-cover assumption is added. The normal public build took 566.02 s and its separate direct replay 249.98 s, with named/expanded arbitrary-universe checks and 25 matching axiom reports.",
      "leanDeclarations": [
        "FanoThreefolds.intrinsicQuarticDoubleSolidStatement_proved"
      ],
      "evidence": [
        {
          "label": "Project source and documentation records retained locally.",
          "kind": "source"
        },
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        }
      ],
      "caveats": [
        "This is intrinsic polarized model recognition. Parameter-family connectedness and deformation classification remain separate."
      ],
      "dependencies": [
        "d2-generation",
        "d2-cover-algebra"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "d2-existence",
      "title": "Quartic double solid: explicit smooth example",
      "statement": "Construct a nonempty smooth quartic double solid over every permitted field, with the proved Fano, polarization, index and Picard invariants.",
      "hypotheses": [
        "Algebraically closed characteristic-zero field k at arbitrary Lean universe u."
      ],
      "conclusion": "Construct a nonempty smooth quartic double solid over every permitted field, with the proved Fano, polarization, index and Picard invariants.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "B",
        "F"
      ],
      "family": "index2",
      "details": "The explicit Fermat native cover is inhabited and satisfies the entire smooth Fano, canonical, polarization, cube, Picard, numerical and exact-index package over every allowed original field. The theorem combines the earlier smooth inhabited branch/cover endpoint with the full supplied-cover invariants. The closing public named and independently expanded checks and separate direct Lean replay passed in 689.94 s and 301.71 s, with 26 matching axiom reports using only propext, Classical.choice and Quot.sound.",
      "leanDeclarations": [
        "FanoThreefolds.fermatQuarticDoubleSolidExistenceStatement_proved",
        "FanoThreefolds.fermatQuarticDoubleSolid_invariants"
      ],
      "evidence": [
        {
          "label": "Project source and documentation records retained locally.",
          "kind": "source"
        },
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        }
      ],
      "caveats": [
        "This is an explicit smooth example with the full invariants over each allowed field. It does not establish a connected parameter family or deformation equivalence."
      ],
      "dependencies": [
        "d2-fermat-example",
        "d2-construction"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "d5-construction",
      "title": "Grassmannian linear section V₅: invariants",
      "statement": "A smooth codimension-three linear section of Gr(2,5)⊂ℙ⁹ has −K=2H, H³=5, Pic=ℤ[H] and exact index two with ρ=1.",
      "hypotheses": [
        "Ground field ℂ; smooth expected-dimensional linear section with H the restricted Plücker bundle."
      ],
      "conclusion": "A smooth codimension-three linear section of Gr(2,5)⊂ℙ⁹ has −K=2H, H³=5, Pic=ℤ[H] and exact index two with ρ=1.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "B"
      ],
      "family": "index2",
      "details": "For every supplied smooth expected-dimensional section by three independent Plücker hyperplanes, the public theorem proves projectivity and integrality on the supplied source, ample restricted Plücker line H, canonical line H^(-2), H³=5, anticanonical cube 40, Pic(X)=Z[H], numerical Picard number one and exact index two. The native-Grassmannian companion retains the actual comapped ideal and polarization. The finite flat projection and split five-point fibre compute the ambient degree; smooth successive cuts transfer degree, adjunction and Picard generation. Public source 33ef73a; final public audit and separate replay at 9b7d9c7.",
      "leanDeclarations": [
        "FanoThreefolds.PanelB.smoothDegreeFiveSectionStatement_proved",
        "FanoThreefolds.PanelB.smoothDegreeFive_nativeSection"
      ],
      "evidence": [
        {
          "label": "Project source and documentation records retained locally.",
          "kind": "source"
        },
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        },
        {
          "label": "Iskovskikh–Prokhorov, Fano Varieties (1999)",
          "url": "https://link.springer.com/book/9783540614685",
          "kind": "literature"
        }
      ],
      "caveats": [
        "The theorem retains its stated field, universe, scheme and polarization hypotheses.",
        "Model recognition and supplied-model invariants do not establish a nonempty parameter open, connectedness or a single deformation class."
      ],
      "dependencies": [],
      "alternativeDependencies": []
    },
    {
      "id": "d5-embedding",
      "title": "Degree five: complete embedding in ℙ⁶",
      "statement": "The primitive degree-five index-two polarization defines its complete closed embedding X ↪ ℙ⁶ over the original field, with pulled-back hyperplane H.",
      "hypotheses": [
        "X is a smooth projective integral threefold over an algebraically closed field k of characteristic zero.",
        "The statement holds at arbitrary Lean universe u over the original field.",
        "H is the supplied ample invertible sheaf, with ω_X⁻¹ ≅ H⊗H and H³=5.",
        "The actual integral Picard group is freely generated by the class of H."
      ],
      "conclusion": "There is a closed immersion over k into polynomial projective six-space; O(1) pulls back to H and its seven sections give the complete system.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "B"
      ],
      "family": "index2",
      "details": "The proof establishes absence of fixed divisors, stalkwise generation, length-two separation and the complete polarized embedding. Public named and independently expanded checks and a separate direct Lean replay passed. All nine transitive axiom reports agree and lie within the standard three-axiom whitelist.",
      "leanDeclarations": [
        "FanoThreefolds.PanelB.degreeFiveCompleteEmbeddingStatement_proved"
      ],
      "evidence": [
        {
          "label": "Project source and documentation records retained locally.",
          "kind": "source"
        },
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        }
      ],
      "caveats": [
        "The primitive Picard-generator hypothesis is retained, not constructed by this result.",
        "A complete embedding and five independent quadrics do not yet identify the whole image ideal or prove the polarized Grassmannian linear-section presentation."
      ],
      "dependencies": [
        "half-sections"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "d5-recognition",
      "title": "Grassmannian linear section V₅: recognise every input",
      "statement": "Every primitive index-two rank-one Fano of degree 5 is isomorphic, with polarization, to a smooth codimension-three linear section of gr(2,5)⊂ℙ⁹.",
      "hypotheses": [
        "X is a smooth projective integral threefold over an algebraically closed field k of characteristic zero.",
        "Statements are intended at arbitrary Lean universe u unless this node explicitly restricts to ℂ.",
        "The conventional numerical Picard number ρ(X) is one.",
        "Pic(X)=ℤ[H], with H primitive and ample; −K_X = rH.",
        "r=2 and H³=5.",
        "X is Fano: its actual anticanonical invertible sheaf ω_X⁻¹ is ample."
      ],
      "conclusion": "Every primitive index-two rank-one Fano of degree 5 is isomorphic, with polarization, to a smooth codimension-three linear section of gr(2,5)⊂ℙ⁹.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "B"
      ],
      "family": "index2",
      "details": "The complete intrinsic theorem is publicly verified. The original ample Picard generator H with anticanonical line H tensor H and H³=5 has seven independent sections and is very ample. Its actual homogeneous image ideal is generated by the five Pfaffians of an alternating linear matrix. The full scheme-theoretic kernel and polarization identify the original X over k with a smooth three-hyperplane section of the native Grassmannian. The actual coordinate ring, four regular parameters, ternary resolution, lifting and spanning arguments are verified. Public source 33ef73a, final checkpoint 9b7d9c7; independent type and axiom replay included.",
      "leanDeclarations": [
        "FanoThreefolds.PanelB.primitiveDegreeFiveRecognitionStatement_proved",
        "FanoThreefolds.PanelB.primitiveDegreeFive_nativeGrassmannianSection"
      ],
      "evidence": [
        {
          "label": "Project source and documentation records retained locally.",
          "kind": "source"
        },
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        },
        {
          "label": "Iskovskikh–Prokhorov, Fano Varieties (1999)",
          "url": "https://link.springer.com/book/9783540614685",
          "kind": "literature"
        }
      ],
      "caveats": [
        "The theorem retains its stated field, universe, scheme and polarization hypotheses.",
        "Model recognition and supplied-model invariants do not establish a nonempty parameter open, connectedness or a single deformation class."
      ],
      "dependencies": [
        "d5-embedding"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "d5-existence",
      "title": "Grassmannian linear section V₅: nonempty family",
      "statement": "The admissible grassmannian linear section v₅ parameter space has a nonempty locus of smooth models with the asserted invariants.",
      "hypotheses": [
        "Ground field ℂ; the admissibility and smoothness conditions in the construction theorem."
      ],
      "conclusion": "The admissible grassmannian linear section v₅ parameter space has a nonempty locus of smooth models with the asserted invariants.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "B",
        "F"
      ],
      "family": "index2",
      "details": "Verified and exported by the main FanoThreefolds library at 238322f. Over every original algebraically closed characteristic-zero field, at arbitrary Lean universe, DegreeFiveParameterOpenStatement constructs an actual open in Spec k[cᵢⱼ] with thirty coefficients. It contains the explicit example and a field-valued coefficient tuple belongs to it exactly when its three hyperplanes are linearly independent and their Grassmannian section is smooth of dimension three. The open is the complement of the proper image of the universal projective Pfaffian incidence locus; the verified tangent-cut criterion proves both directions. Each resulting section has the already proved supplied-model invariants recorded in d5-construction. The public build, independent expanded-type checks, normal axiom audit and separate direct Lean replay passed, with four matching standard-only axiom reports. The accepted statement is unchanged.",
      "leanDeclarations": [
        "FanoThreefolds.PanelB.degreeFiveParameterOpenStatement_proved",
        "FanoThreefolds.PanelB.dualAvoidanceOpen",
        "FanoThreefolds.PanelB.coefficientPoint_mem_dualAvoidanceOpen_iff",
        "FanoThreefolds.PanelB.exists_coefficientPoint_dualAvoidanceOpen"
      ],
      "evidence": [
        {
          "label": "Project source and documentation records retained locally.",
          "kind": "source"
        },
        {
          "label": "Project verification records retained locally.",
          "kind": "audit"
        },
        {
          "label": "De Biase–Fatighenti–Tanturri, Fano 3-folds from homogeneous vector bundles over Grassmannians",
          "url": "https://arxiv.org/abs/2009.13382",
          "kind": "literature"
        }
      ],
      "caveats": [
        "The statement and original field/universe are preserved. The supplied-model invariants are supplied by the separately verified d5-construction theorem.",
        "Connectedness and deformation-family identification are later obligations."
      ],
      "dependencies": [
        "d5-construction"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "genus-numerics",
      "title": "Index-one numerical genus and sections",
      "statement": "For primitive H=−K_X, H³=2g−2 with integral g≥2, and h⁰(H)=g+2 after the required vanishing and Riemann–Roch comparisons.",
      "hypotheses": [
        "X is a smooth projective integral threefold over its original algebraically closed characteristic-zero field, at arbitrary Lean universe u.",
        "The actual anticanonical invertible sheaf A is ample and the conventional numerical Picard number is one.",
        "The greatest positive integral Picard divisibility exponent of A is exactly one; a primitive Picard generator is not an extra hypothesis."
      ],
      "conclusion": "For primitive H=−K_X, H³=2g−2 with integral g≥2, and h⁰(H)=g+2 after the required vanishing and Riemann–Roch comparisons.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "E"
      ],
      "family": "index1",
      "details": "The actual anticanonical sheaf A itself generates the full integral Picard group. Its section space is finite dimensional, all positive cohomology vanishes, and an integer g ≥ 2 satisfies the pinned actual cube A³ = 2g − 2 and h⁰(A) = g + 2. The generator is derived from conventional rank-one and exact-index-one inputs. This gives no upper genus bound and does not exclude genus eleven.",
      "leanDeclarations": [
        "FanoThreefolds.PanelE.genusNumericsStatement_proved",
        "FanoThreefolds.PanelE.indexOneAnticanonicalGenerator"
      ],
      "evidence": [
        {
          "label": "2 December 2026: public library build, 16 type ascriptions and separate direct Lean replay; 43 matching standard-only axiom reports.",
          "kind": "verification"
        },
        {
          "label": "Iskovskikh–Prokhorov, Fano Varieties (1999)",
          "url": "https://link.springer.com/book/9783540614685",
          "kind": "literature"
        }
      ],
      "caveats": [
        "The allowed genus list and its exclusions remain open."
      ],
      "dependencies": [
        "rank-reduction"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "genus-bound",
      "title": "Allowed genera and exclusion of eleven",
      "statement": "Every smooth projective integral Fano threefold with numerical Picard number one and exact integral index one, over its original algebraically closed characteristic-zero field at arbitrary Lean universe, has anticanonical genus in {2,3,4,5,6,7,8,9,10,12}. The actual anticanonical class generates the integral Picard group, its cube is 2g−2, and its finite-dimensional space of sections has dimension g+2. Genus eleven and all genera above twelve are excluded.",
      "hypotheses": [
        "Original algebraically closed characteristic-zero field k, at arbitrary Lean universe u.",
        "X is a smooth projective integral threefold over k.",
        "The actual anticanonical invertible sheaf is ample.",
        "The conventional numerical Picard number is one and the greatest positive integral anticanonical divisibility is exactly one."
      ],
      "conclusion": "Every smooth projective integral Fano threefold with numerical Picard number one and exact integral index one, over its original algebraically closed characteristic-zero field at arbitrary Lean universe, has anticanonical genus in {2,3,4,5,6,7,8,9,10,12}. The actual anticanonical class generates the integral Picard group, its cube is 2g−2, and its finite-dimensional space of sections has dimension g+2. Genus eleven and all genera above twelve are excluded.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "E"
      ],
      "family": "index1",
      "details": "The proof excludes anticanonical volumes 20 and at least 24 by line/conic projections, realized section-product inequalities and a minimal subsystem. A smooth polarized image is forced to have anticanonical class 2L; a primitive del Pezzo hyperplane section supplies a line, contradicting the strict product bound. The integral Picard generator and both numerical formulas are conclusions, with no supplied-model, assumed-line, K3 Picard-rank or Brill–Noether hypothesis.",
      "leanDeclarations": [
        "FanoThreefolds.PanelE.GenusBound.genusBoundStatement_proved",
        "FanoThreefolds.PanelE.GenusBound.genusBound_public_expanded"
      ],
      "evidence": [
        {
          "kind": "verification",
          "label": "Accepted at 65471c8 on 17 December 2026. The intrinsic genus bound passed all 239 source-matched ordinary task-module builds, the full public-library build, named and independently expanded arbitrary-universe public audit and a separate direct Lean replay on 17 December 2026. Both public endpoint axiom inventories contain exactly propext, Classical.choice and Quot.sound. The acceptance records 240 closure sources, including the separate public audit, and preserves all twelve pins and 150 pre-existing worktree entries."
        },
        {
          "label": "Iskovskikh–Prokhorov, Fano Varieties (1999)",
          "url": "https://link.springer.com/book/9783540614685",
          "kind": "literature"
        }
      ],
      "caveats": [
        "This is the exhaustive intrinsic numerical genus range. It does not itself recognise the higher-genus model or finish the seventeen-family classification.",
        "The normal builds and separate direct replay use the same Lean implementation and cached pinned upstream proofs. No fresh downloaded-release build, Linux comparator or independently implemented proof-kernel check is claimed."
      ],
      "dependencies": [
        "genus-numerics",
        "anticanonical-map",
        "adjunction-interface"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "anticanonical-map",
      "title": "Anticanonical map and its alternatives",
      "statement": "The actual complete anticanonical system is globally generated. Its finite morphism is a closed immersion or a finite dominant surjective function-field degree-two map onto its scheme-theoretic image, over the original field.",
      "hypotheses": [
        "X is a smooth projective integral threefold over its original algebraically closed characteristic-zero field, at arbitrary Lean universe u.",
        "The actual anticanonical invertible sheaf A is ample and the conventional numerical Picard number is one.",
        "The greatest positive integral Picard divisibility exponent of A is exactly one; a primitive Picard generator is not an extra hypothesis."
      ],
      "conclusion": "The actual complete anticanonical system is globally generated. Its finite morphism is a closed immersion or a finite dominant surjective function-field degree-two map onto its scheme-theoretic image, over the original field.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "E"
      ],
      "family": "index1",
      "details": "For every smooth projective integral Fano threefold over its original algebraically closed characteristic-zero field, at arbitrary Lean universe, numerical Picard number one and exact integral index one imply generation of the actual anticanonical sheaf at every stalk. The complete finite map has hyperplane pullback isomorphic to that sheaf, bijective pullback on complete linear sections, and is either a closed immersion or finite dominant surjective of function-field degree two onto its integral scheme-theoretic image. No extra regular-member, generation or image-normality premise is imposed. Failure is transported using the complete base ideal, all marked stalk powers and an actual anticanonical hyperplane-power isomorphism. The contradiction uses a uniquely chosen smooth exceptional component of the product with P1, a threshold bound at most 3/2, first-multiple positivity, Kawamata–Viehweg vanishing and a sectionful numerically equivalent replacement from its Stein curve. The separate general minimal-centre fourfold H1 lemma is not needed and remains unverified.",
      "leanDeclarations": [
        "FanoThreefolds.PanelE.generalAnticanonicalStatement_proved",
        "FanoThreefolds.PanelE.anticanonicalGlobalGenerationStatement_proved",
        "FanoThreefolds.PanelE.anticanonicalMapStatement_proved",
        "FanoThreefolds.PanelE.anticanonicalFailure_has_complex_doubled_stalk",
        "FanoThreefolds.PanelE.singleTie_exists_on_actual_product",
        "FanoThreefolds.PanelE.singleTie_component_vanishing",
        "FanoThreefolds.PanelE.steinCurve_exists_sectionful_numerical_replacement",
        "FanoThreefolds.PanelE.singleTie_stein_curve_contradiction",
        "FanoThreefolds.PanelE.anticanonical_no_doubled_point_by_singleTie"
      ],
      "evidence": [
        {
          "kind": "verification",
          "label": "6 December 2026, accepted source df9946e: unconditional original-field theorem passed the public build, twelve expanded examples and separate direct replay; seventy matching standard-three-axiom inventories. Polarization and marked-field suites have fifty-six and twenty-nine inventories."
        }
      ],
      "caveats": [
        "Degree two is function-field degree onto the actual scheme-theoretic image; flatness over a general singular image is not asserted.",
        "This theorem does not supply genus bounds, identify every possible image, or prove the seventeen-family deformation classification.",
        "The proof uses vanishing on one smooth exceptional component. No uniform fourfold minimal-centre H1 theorem or independently implemented proof-kernel check is claimed."
      ],
      "dependencies": [
        "genus-numerics"
      ],
      "alternativeDependencies": [],
      "milestoneKinds": [
        "conditional"
      ]
    },
    {
      "id": "low-genus-rings",
      "title": "Low-genus section rings and equations",
      "statement": "For a smooth projective rank-one exact-index-one Fano threefold over its original algebraically closed characteristic-zero field, the actual anticanonical graded section ring in genera two through five has its full weighted hypersurface or complete-intersection presentation, including both genus-three alternatives.",
      "hypotheses": [
        "The original field k is algebraically closed of characteristic zero, at arbitrary Lean universe.",
        "X is a smooth projective integral threefold with numerical Picard number one.",
        "The actual anticanonical invertible sheaf A is ample with exact integral index one.",
        "The relevant branch has actual anticanonical cube 2, 4, 6 or 8, respectively."
      ],
      "conclusion": "For a smooth projective rank-one exact-index-one Fano threefold over its original algebraically closed characteristic-zero field, the actual anticanonical graded section ring in genera two through five has its full weighted hypersurface or complete-intersection presentation, including both genus-three alternatives.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "E"
      ],
      "family": "index1",
      "details": "Constructs homogeneous images of every generator in the actual tensor-power section ring, a surjective polynomial algebra map, equality of its entire kernel with the relation ideal, and a regular relation sequence. Genus two: weights (1,1,1,1,3), sextic monic in the cover square. Genus three: a quartic in five degree-one variables OR weights (1,1,1,1,1,2) with a base quadric and a quartic monic in the cover square. Genus four: degrees (2,3) in six degree-one variables. Genus five: degrees (2,2,2) in seven degree-one variables. Base equations avoid the cover coordinate. The proof compares actual multiplication, regular-cut restriction and finite-flat-cover descent; a Hilbert-series equality alone is not used as a ring identification.",
      "leanDeclarations": [
        "FanoThreefolds.PanelE.API20261207.lowGenusRingsStatement_proved"
      ],
      "evidence": [
        {
          "kind": "verification",
          "label": "Accepted source 917b89b: frozen fresh replay, public-root import, named/expanded arbitrary-universe statements, standard-three-axiom audit and separate direct Lean replay passed."
        }
      ],
      "caveats": [
        "The genus-three double-quadric alternative is retained; the theorem does not assert that all genus-three anticanonical maps embed.",
        "No allowed-genus bound, connected parameter-family or deformation-equivalence assertion is proved by this endpoint."
      ],
      "dependencies": [
        "anticanonical-map",
        "g2-recognition",
        "g3-recognition",
        "g4-recognition",
        "g5-recognition"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "k3-sections",
      "title": "K3 anticanonical sections",
      "statement": "Every smooth projective rank-one exact-index-one Fano threefold over its original algebraically closed characteristic-zero field admits a smooth integral anticanonical K3 section with its actual ample restricted polarization.",
      "hypotheses": [
        "The original field k is algebraically closed of characteristic zero, at arbitrary Lean universe.",
        "X is a smooth projective integral threefold with numerical Picard number one.",
        "The actual anticanonical invertible sheaf A is ample and has exact integral index one."
      ],
      "conclusion": "Every smooth projective rank-one exact-index-one Fano threefold over its original algebraically closed characteristic-zero field admits a smooth integral anticanonical K3 section with its actual ample restricted polarization.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "E"
      ],
      "family": "index1",
      "details": "Constructs a nonzero regular section of the actual anticanonical sheaf. Its zero scheme is smooth and integral of dimension two. The actual second relative differential forms are isomorphic to the structure sheaf and H¹(O)=0. The restricted anticanonical line is ample, its self-intersection equals A³ on the original threefold, and H⁰(X,A) → H⁰(S,A|S) is surjective. All assertions are over the original field at arbitrary universe. The construction uses the verified low-genus polarized models and the general anticanonical map, then Bertini, adjunction and cohomology.",
      "leanDeclarations": [
        "FanoThreefolds.PanelE.API20261207.k3SectionsStatement_proved"
      ],
      "evidence": [
        {
          "kind": "verification",
          "label": "Accepted source 9418efe: original-field arbitrary-universe target, independent expansion, public import, standard-three-axiom audits and separate direct Lean replay passed."
        }
      ],
      "caveats": [
        "This is an existence theorem for a suitable member; it does not assert that every anticanonical member is smooth.",
        "No Picard-rank-one or Brill–Noether assertion about the K3 surface is proved here. Additional conditions needed for the open Mukai-bundle route remain separate obligations."
      ],
      "dependencies": [
        "anticanonical-map"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "mukai-bundles",
      "title": "Mukai bundles and extension from K3 sections",
      "statement": "Construct the stable bundles with the required ranks, Chern data, generation and cohomology, and extend them to the threefold where the chosen model theorem requires it.",
      "hypotheses": [
        "X is a smooth projective integral threefold over an algebraically closed field k of characteristic zero.",
        "Statements are intended at arbitrary Lean universe u unless this node explicitly restricts to ℂ.",
        "The conventional numerical Picard number ρ(X) is one.",
        "Pic(X)=ℤ[H], with H primitive and ample; −K_X = rH.",
        "r=1; the applicable genus and K3/Brill–Noether hypotheses must be proved.",
        "X is Fano: its actual anticanonical invertible sheaf ω_X⁻¹ is ample."
      ],
      "conclusion": "Construct the stable bundles with the required ranks, Chern data, generation and cohomology, and extend them to the threefold where the chosen model theorem requires it.",
      "status": "planned",
      "origin": "unassigned",
      "panels": [
        "E"
      ],
      "family": "index1",
      "details": "Literature target in the local roadmap. “Planned” means no matching verified local endpoint is recorded; it does not assert that the result is absent from all Lean libraries. Smooth polarized anticanonical K3 sections are now available. Additional Picard/Brill–Noether inputs and the construction and extension of the required Mukai bundles remain open. Optional additional route: all individual numerical recognition theorems are now accepted without completing this general route.",
      "leanDeclarations": [],
      "evidence": [
        {
          "label": "Project source and documentation records retained locally.",
          "kind": "source"
        },
        {
          "label": "Bayer–Kuznetsov–Macrì, Mukai bundles on Fano threefolds",
          "url": "https://arxiv.org/abs/2402.07154",
          "kind": "literature"
        }
      ],
      "caveats": [
        "The verified K3-section theorem supplies no K3 Picard-rank-one or Brill–Noether conclusion."
      ],
      "dependencies": [
        "k3-sections"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "mukai-route",
      "title": "High-genus homogeneous-model route",
      "statement": "Recover the genus 6,7,8,9,10,12 models from vector bundles, their sections and the appropriate homogeneous or cone geometry, including special members.",
      "hypotheses": [
        "X is a smooth projective integral threefold over an algebraically closed field k of characteristic zero.",
        "Statements are intended at arbitrary Lean universe u unless this node explicitly restricts to ℂ.",
        "The conventional numerical Picard number ρ(X) is one.",
        "Pic(X)=ℤ[H], with H primitive and ample; −K_X = rH.",
        "r=1 and g∈{6,7,8,9,10,12}.",
        "X is Fano: its actual anticanonical invertible sheaf ω_X⁻¹ is ample."
      ],
      "conclusion": "Recover the genus 6,7,8,9,10,12 models from vector bundles, their sections and the appropriate homogeneous or cone geometry, including special members.",
      "status": "planned",
      "origin": "unassigned",
      "panels": [
        "E"
      ],
      "family": "index1",
      "details": "Optional complete proof route. The net-of-forms genus-twelve case and special Gushel–Mukai members require their own constructions. Optional additional route: all individual numerical recognition theorems are now accepted without completing this general route.",
      "leanDeclarations": [],
      "evidence": [
        {
          "label": "Project source and documentation records retained locally.",
          "kind": "source"
        },
        {
          "label": "Bayer–Kuznetsov–Macrì, Mukai models of Fano varieties",
          "url": "https://arxiv.org/abs/2501.16157",
          "kind": "literature"
        }
      ],
      "caveats": [],
      "dependencies": [
        "mukai-bundles"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "projection-route",
      "title": "High-genus birational projection route",
      "statement": "Use lines, conics, projection, controlled birational transformations and reconstruction to recognise all high-genus rank-one Fanos.",
      "hypotheses": [
        "X is a smooth projective integral threefold over an algebraically closed field k of characteristic zero.",
        "Statements are intended at arbitrary Lean universe u unless this node explicitly restricts to ℂ.",
        "The conventional numerical Picard number ρ(X) is one.",
        "Pic(X)=ℤ[H], with H primitive and ample; −K_X = rH.",
        "r=1 and g∈{6,7,8,9,10,12}.",
        "X is Fano: its actual anticanonical invertible sheaf ω_X⁻¹ is ample."
      ],
      "conclusion": "Use lines, conics, projection, controlled birational transformations and reconstruction to recognise all high-genus rank-one Fanos.",
      "status": "planned",
      "origin": "unassigned",
      "panels": [
        "E"
      ],
      "family": "index1",
      "details": "Alternative to the full Mukai-bundle route. One must control every exceptional case and prove reconstruction; both complete routes are not mandatory. Optional additional route: all individual numerical recognition theorems are now accepted without completing this general route.",
      "leanDeclarations": [],
      "evidence": [
        {
          "label": "Project source and documentation records retained locally.",
          "kind": "source"
        },
        {
          "label": "Iskovskikh–Prokhorov, Fano Varieties (1999)",
          "url": "https://link.springer.com/book/9783540614685",
          "kind": "literature"
        }
      ],
      "caveats": [],
      "dependencies": [
        "genus-numerics"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "g3-special",
      "title": "Genus three: double-quadric-to-quartic deformation",
      "statement": "Every smooth rank-one index-one genus-three Fano threefold over its original algebraically closed characteristic-zero field occurs in an actual connected smooth proper one-parameter family containing a quartic threefold. The original fibre is identified over that field, and every rational fibre retains the genus-three Fano package.",
      "hypotheses": [
        "The original field k is algebraically closed of characteristic zero, at arbitrary Lean universe u.",
        "X is a smooth projective integral threefold over k.",
        "Its actual anticanonical invertible sheaf is ample, has exact integral index one and cube four.",
        "The conventional numerical Picard number is one; no supplied model or deformation is assumed."
      ],
      "conclusion": "Every smooth rank-one index-one genus-three Fano threefold over its original algebraically closed characteristic-zero field occurs in an actual connected smooth proper one-parameter family containing a quartic threefold. The original fibre is identified over that field, and every rational fibre retains the genus-three Fano package.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "E"
      ],
      "family": "index1",
      "details": "Intrinsic recognition gives either a quartic or a double quadric. The quartic branch uses a constant family. For the double branch the actual section ring gives the weighted pencil Q(x)-t*y=0, y^2-G(x)=0. Cartesian Proj base change identifies the original fibre; nonzero parameters give the full quartic ideal (Q^2-t^2*G). A Koszul-syzygy and torsion-free-over-k[t] argument proves flatness. Properness and the smooth fibre at zero produce a connected smooth open base containing zero and a nonzero rational point. Each rational fibre has the required Picard rank, exact index and volume.",
      "leanDeclarations": [
        "FanoThreefolds.PanelE.API20261208.genusThreeDeformationStatement_proved"
      ],
      "evidence": [
        {
          "kind": "verification",
          "label": "Accepted source ee2ba2b: fresh task replay, public-root import, named/expanded arbitrary-universe audit and separate direct Lean invocation; matching transitive axioms propext, Classical.choice and Quot.sound."
        }
      ],
      "caveats": [
        "The conclusion connects every intrinsic genus-three member to some quartic. Connectedness of the entire quartic locus and the complete seventeen-family classification remain separate.",
        "Fibre invariant assertions quantify over k-rational points of the original-field curve. This is an actual scheme-theoretic family, not an assumed deformation certificate."
      ],
      "dependencies": [
        "g3-recognition",
        "low-genus-rings",
        "g3-construction"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "g6-special",
      "title": "Genus six: ordinary and special Gushel–Mukai",
      "statement": "The genus-six recognition covers the suitable quadric sections of linear sections of the cone over Gr(2,5), including ordinary and special members.",
      "hypotheses": [
        "X is smooth projective integral over an algebraically closed characteristic-zero field k, at arbitrary Lean universe.",
        "The actual anticanonical line is ample, numerical Picard number is one and its exact positive integral divisibility index is one.",
        "The anticanonical genus is six. No model, auxiliary bundle, K3 Picard rank, Brill–Noether or general-member premise is supplied."
      ],
      "conclusion": "Every intrinsic smooth projective integral Fano threefold over its original algebraically closed characteristic-zero field, at arbitrary Lean universe, of numerical Picard number one, exact integral index one and genus six has an actual complete anticanonical embedding X → P7 → P10. Three independent linear forms and an ambient quadric cut its entire scheme ideal out of the projective cone over Gr(2,5). The intersection avoids the vertex; the recovered seven-plane either avoids the vertex (ordinary) or contains it with the quadric nonzero there (special). Hyperplane pullback and the full linear-section restriction kernel are proved. No supplied model, auxiliary bundle, K3 Picard rank, Brill–Noether or general-member premise is assumed.",
      "status": "verified",
      "origin": "accepted original-field Lean theorem",
      "panels": [
        "E"
      ],
      "family": "index1",
      "details": "Every intrinsic smooth projective integral Fano threefold over its original algebraically closed characteristic-zero field, at arbitrary Lean universe, of numerical Picard number one, exact integral index one and genus six has an actual complete anticanonical embedding X → P7 → P10. Three independent linear forms and an ambient quadric cut its entire scheme ideal out of the projective cone over Gr(2,5). The intersection avoids the vertex; the recovered seven-plane either avoids the vertex (ordinary) or contains it with the quadric nonzero there (special). Hyperplane pullback and the full linear-section restriction kernel are proved. No supplied model, auxiliary bundle, K3 Picard rank, Brill–Noether or general-member premise is assumed.",
      "leanDeclarations": [
        "FanoThreefolds.PanelE.GenusSixRecognition.genusSixRecognitionStatement_proved",
        "FanoThreefolds.PanelE.GenusSixRecognition.genusSixRecognition_public_expanded"
      ],
      "evidence": [
        {
          "kind": "verification",
          "label": "Accepted at 9157e2d. Genus-six intrinsic recognition passed all 40 ordinary module builds, the public-library root, the named and independently expanded public audit and a separate direct Lean public audit on 21 December 2026. Both public endpoint inventories contain exactly propext, Classical.choice and Quot.sound. Independent adviser review checked 41 accepted source hashes and 82 saved objects and Lake traces; twelve pins and 150 pre-existing worktree entries were preserved. Pinned cached upstream proofs and the same Lean implementation were reused. No fresh downloaded-release build, artifact-cleared task replay, Linux comparator or independently implemented proof-kernel verification is claimed."
        },
        {
          "label": "Bayer–Kuznetsov–Macrì, Mukai models of Fano varieties",
          "url": "https://arxiv.org/abs/2501.16157",
          "kind": "literature"
        }
      ],
      "caveats": [
        "Ordinary and special cases are conclusions of the same intrinsic recognition theorem; these two map cards are two views of that accepted result.",
        "The whole scheme ideal, vertex avoidance and complete linear-section restriction are proved over the original field.",
        "The final classification assembly remains separate; card counts do not measure mathematical effort."
      ],
      "dependencies": [
        "g6-recognition"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "g2-construction",
      "title": "g=2: Sextic double solid invariants",
      "statement": "An admissible smooth model of the following form: a double cover of ℙ³ branched along a smooth sextic has primitive −K=H, H³=2, Pic=ℤ[H] and ρ=1.",
      "hypotheses": [
        "Ground field ℂ; an admissible expected-dimensional smooth model in the indicated presentation is supplied."
      ],
      "conclusion": "An admissible smooth model of the following form: a double cover of ℙ³ branched along a smooth sextic has primitive −K=H, H³=2, Pic=ℤ[H] and ρ=1.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "E"
      ],
      "family": "index1",
      "details": "For every nonzero sextic with smooth actual branch scheme in polynomial P³, the literal O ⊕ O(-3) cyclic cover is finite flat of rank two and is a smooth projective integral threefold. Its canonical bundle is the pulled-back O(-1), its anticanonical line is the ample pulled-back hyperplane H, and H³ = (-K)³ = 2. The integral Picard group is freely generated by H, numerical Picard number is one and the exact integral-Picard index is one. Branch-ideal agreement and actual odd multiplication are proved; the desired invariants are conclusions.",
      "leanDeclarations": [
        "FanoThreefolds.PanelE.genusTwoConstructionStatement_proved"
      ],
      "evidence": [
        {
          "kind": "verification",
          "label": "3 December 2026: public build, six named/separately expanded type ascriptions and 98 matching normal/direct standard-only transitive axiom lists, including 56 theorems."
        },
        {
          "label": "De Biase–Fatighenti–Tanturri, Fano 3-folds from homogeneous vector bundles over Grassmannians",
          "url": "https://arxiv.org/abs/2009.13382",
          "kind": "literature"
        },
        {
          "label": "Bayer–Kuznetsov–Macrì, Mukai models of Fano varieties",
          "url": "https://arxiv.org/abs/2501.16157",
          "kind": "literature"
        }
      ],
      "caveats": [
        "Original algebraically closed characteristic-zero field and arbitrary Lean universe are retained.",
        "Connectedness and deformation-family identification remain separate open targets."
      ],
      "dependencies": [],
      "alternativeDependencies": []
    },
    {
      "id": "g2-recognition",
      "title": "g=2: recognise every Fano",
      "statement": "Every smooth complex rank-one index-one Fano of genus 2 is isomorphic as a polarized variety to a double cover of ℙ³ branched along a smooth sextic.",
      "hypotheses": [
        "X is a smooth projective integral threefold over an algebraically closed field k of characteristic zero.",
        "Statements are intended at arbitrary Lean universe u unless this node explicitly restricts to ℂ.",
        "The conventional numerical Picard number ρ(X) is one.",
        "Pic(X)=ℤ[H], with H primitive and ample; −K_X = rH.",
        "r=1; g=2.",
        "X is Fano: its actual anticanonical invertible sheaf ω_X⁻¹ is ample."
      ],
      "conclusion": "Every smooth complex rank-one index-one Fano of genus 2 is isomorphic as a polarized variety to a double cover of ℙ³ branched along a smooth sextic.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "E"
      ],
      "family": "index1",
      "details": "Every conventional numerical-rank-one, exact-index-one smooth Fano threefold of anticanonical cube two is identified over its original field with the actual sextic cyclic double cover of polynomial P³. The original four-section complete anticanonical system generates every stalk and gives a finite flat rank-two projection. Its genuine odd multiplication is a nonzero homogeneous sextic, with branch-ideal agreement and smooth branch. The model isomorphism commutes with the original projection and preserves the actual anticanonical polarization. No generation or Picard-generator premise is added.",
      "leanDeclarations": [
        "FanoThreefolds.PanelE.genusTwoRecognitionStatement_proved",
        "FanoThreefolds.PanelE.genusTwoCoverAlgebraStatement_proved",
        "FanoThreefolds.PanelE.genusTwoCompleteMap_of_volume_two"
      ],
      "evidence": [
        {
          "kind": "verification",
          "label": "3 December 2026: public build, six named/separately expanded type ascriptions and 98 matching normal/direct standard-only transitive axiom lists, including 56 theorems."
        },
        {
          "label": "Iskovskikh–Prokhorov, Fano Varieties (1999)",
          "url": "https://link.springer.com/book/9783540614685",
          "kind": "literature"
        },
        {
          "label": "Bayer–Kuznetsov–Macrì, Mukai models of Fano varieties",
          "url": "https://arxiv.org/abs/2501.16157",
          "kind": "literature"
        }
      ],
      "caveats": [
        "Original algebraically closed characteristic-zero field and arbitrary Lean universe are retained.",
        "Connectedness and deformation-family identification remain separate open targets."
      ],
      "dependencies": [
        "anticanonical-map"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "g2-existence",
      "title": "g=2: nonempty smooth model locus",
      "statement": "There is a nonempty parameter locus of admissible smooth genus-2 models with the stated rank-one Fano invariants.",
      "hypotheses": [
        "Ground field ℂ; the corresponding model and its admissibility conditions."
      ],
      "conclusion": "There is a nonempty parameter locus of admissible smooth genus-2 models with the stated rank-one Fano invariants.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "E",
        "F"
      ],
      "family": "index1",
      "details": "The actual affine coefficient scheme has 84 coordinates for sextics in four variables. A nonempty Zariski-open contains the Fermat equation x0^6 + x1^6 + x2^6 + x3^6. For every extension field in the original universe, coefficient-point membership is equivalent to the equation being nonzero and its actual branch being smooth. Over algebraically closed coefficient fields, the associated literal cyclic cover has the full supplied-model invariant package. Cartesian branch-fibre and restricted-hyperplane comparisons are verified. The affine parameter retains equation scale.",
      "leanDeclarations": [
        "FanoThreefolds.PanelE.genusTwoExistenceStatement_proved",
        "FanoThreefolds.PanelE.genusTwoFermatDoubleSolid"
      ],
      "evidence": [
        {
          "kind": "verification",
          "label": "3 December 2026: public build, six named/separately expanded type ascriptions and 98 matching normal/direct standard-only transitive axiom lists, including 56 theorems."
        },
        {
          "label": "De Biase–Fatighenti–Tanturri, Fano 3-folds from homogeneous vector bundles over Grassmannians",
          "url": "https://arxiv.org/abs/2009.13382",
          "kind": "literature"
        },
        {
          "label": "Bayer–Kuznetsov–Macrì, Mukai models of Fano varieties",
          "url": "https://arxiv.org/abs/2501.16157",
          "kind": "literature"
        }
      ],
      "caveats": [
        "Original algebraically closed characteristic-zero field and arbitrary Lean universe are retained.",
        "Connectedness and deformation-family identification remain separate open targets.",
        "A universal branch scheme and cyclic covers for specialized equations are supplied; no additional universal double-cover family over the entire coefficient base is claimed."
      ],
      "dependencies": [
        "g2-construction"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "g3-construction",
      "title": "g=3: Quartic or double quadric invariants",
      "statement": "An admissible smooth model of the following form: a quartic in ℙ⁴ or a double cover of a smooth Q³ branched in |4H_Q| has primitive −K=H, H³=4, Pic=ℤ[H] and ρ=1.",
      "hypotheses": [
        "Ground field ℂ; an admissible expected-dimensional smooth model in the indicated presentation is supplied."
      ],
      "conclusion": "An admissible smooth model of the following form: a quartic in ℙ⁴ or a double cover of a smooth Q³ branched in |4H_Q| has primitive −K=H, H³=4, Pic=ℤ[H] and ρ=1.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "E"
      ],
      "family": "index1",
      "details": "Both supplied genus-three branches are proved together. For an actual smooth quartic in P⁴, the accepted quartic theorem applies. For an actual finite flat cover of a supplied smooth equation quadric, whose structure-sheaf algebra is the cyclic algebra O_Q ⊕ O_Q(-2) with a nonzero smooth branch section in O_Q(4), the original source is a smooth projective integral threefold with canonical sheaf the pulled-back O_Q(-1). Its ample anticanonical hyperplane has cube four, generates the full integral Picard group, gives numerical Picard number one and exact index one. The five anticanonical sections generate every stalk in both models. All statements retain the original algebraically closed characteristic-zero field and arbitrary universe.",
      "leanDeclarations": [
        "FanoThreefolds.PanelE.genusThreeConstructionStatement_proved",
        "FanoThreefolds.PanelE.smoothDoubleQuadricStatement_proved",
        "FanoThreefolds.PanelE.smoothDoubleQuadric_anticanonicalLinearSystem",
        "FanoThreefolds.PanelE.smoothQuarticThreefoldStatement_proved"
      ],
      "evidence": [
        {
          "label": "2 December 2026: public builds, independently expanded types and separate direct replay; 247 distinct matching standard-only transitive axiom inventories across three audits.",
          "kind": "verification"
        },
        {
          "label": "De Biase–Fatighenti–Tanturri, Fano 3-folds from homogeneous vector bundles over Grassmannians",
          "url": "https://arxiv.org/abs/2009.13382",
          "kind": "literature"
        },
        {
          "label": "Bayer–Kuznetsov–Macrì, Mukai models of Fano varieties",
          "url": "https://arxiv.org/abs/2501.16157",
          "kind": "literature"
        }
      ],
      "caveats": [
        "This supplies invariants for both given model presentations; intrinsic recognition of every genus-three Fano remains open.",
        "No deformation-family identification follows from the supplied-model theorem."
      ],
      "dependencies": [],
      "alternativeDependencies": []
    },
    {
      "id": "g3-recognition",
      "title": "g=3: recognise every Fano",
      "statement": "Every smooth projective integral rank-one exact-index-one Fano threefold of genus three, over its original algebraically closed characteristic-zero field, has a complete anticanonical quartic embedding in P4 or is the finite flat double cover of its smooth quadric image branched in a smooth quartic divisor.",
      "hypotheses": [
        "X is a smooth projective integral threefold over an algebraically closed field k of characteristic zero.",
        "Statements are intended at arbitrary Lean universe u unless this node explicitly restricts to ℂ.",
        "The conventional numerical Picard number ρ(X) is one.",
        "Pic(X)=ℤ[H], with H primitive and ample; −K_X = rH.",
        "r=1; g=3.",
        "X is Fano: its actual anticanonical invertible sheaf ω_X⁻¹ is ample."
      ],
      "conclusion": "Every smooth projective integral rank-one exact-index-one Fano threefold of genus three, over its original algebraically closed characteristic-zero field, has a complete anticanonical quartic embedding in P4 or is the finite flat double cover of its smooth quadric image branched in a smooth quartic divisor.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "E"
      ],
      "family": "index1",
      "details": "Verified at arbitrary Lean universe from numerical Picard number one, exact integral index one and anticanonical cube four. Both alternatives identify the actual anticanonical polarization and the complete linear sections over the original field. The embedding branch identifies the whole quartic ideal. The cover branch proves a smooth quadric scheme image, finite flat rank two, trace-zero line O_Q(-2), the actual quartic multiplication and smooth branch divisor, and an isomorphism with the cyclic cover commuting with its projection. No supplied-model, generation, embedding or image-smoothness premise is added.",
      "leanDeclarations": [
        "FanoThreefolds.PanelE.LowGenus.genusThreeRecognitionStatement_proved"
      ],
      "evidence": [
        {
          "kind": "verification",
          "label": "7 December 2026, accepted checkpoint 837564d: public import, named and independently expanded arbitrary-universe statements, matching standard-three-axiom inventories and separate direct Lean replay passed."
        }
      ],
      "caveats": [
        "Both quartic and double-quadric presentations are included in this one recognition theorem; this is not a claim of two distinct deformation-family labels.",
        "The sharp genus bound and all individual recognition branches are separately accepted; final seventeen-family classification assembly remains open."
      ],
      "dependencies": [
        "anticanonical-map",
        "genus-numerics"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "g3-existence",
      "title": "g=3: nonempty smooth model locus",
      "statement": "There is a nonempty parameter locus of admissible smooth genus-3 models with the stated rank-one Fano invariants.",
      "hypotheses": [
        "Ground field ℂ; the corresponding model and its admissibility conditions."
      ],
      "conclusion": "There is a nonempty parameter locus of admissible smooth genus-3 models with the stated rank-one Fano invariants.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "E",
        "F"
      ],
      "family": "index1",
      "details": "The actual quartic coefficient space has 70 homogeneous coordinates, hence projective dimension 69. The universal incidence family over it has a nonempty smooth proper relative-dimension-three open containing the Fermat parameter. Over field extensions in the contract, membership is equivalent to smoothness of the supplied nonzero quartic equation. The actual fibres and hyperplane polarizations are compared by pullback squares, and nonzero scalar multiples give the same parameter point. The supplied invariant theorem applies over algebraically closed extension fields. This proves the stated nonempty genus-three model locus without a connectedness or deformation-family claim.",
      "leanDeclarations": [
        "FanoThreefolds.PanelE.QuarticFamily.quarticParameterFamilyStatement_proved",
        "FanoThreefolds.PanelE.smoothQuarticThreefoldExistenceStatement_proved"
      ],
      "evidence": [
        {
          "label": "2 December 2026: public builds, independently expanded types and separate direct replay; 247 distinct matching standard-only transitive axiom inventories across three audits.",
          "kind": "verification"
        },
        {
          "label": "De Biase–Fatighenti–Tanturri, Fano 3-folds from homogeneous vector bundles over Grassmannians",
          "url": "https://arxiv.org/abs/2009.13382",
          "kind": "literature"
        },
        {
          "label": "Bayer–Kuznetsov–Macrì, Mukai models of Fano varieties",
          "url": "https://arxiv.org/abs/2501.16157",
          "kind": "literature"
        }
      ],
      "caveats": [
        "The parameter locus is a nonempty smooth quartic-model locus; it is not a classification of all genus-three inputs.",
        "Connectedness and comparison with the double-quadric presentation as a deformation family remain separate."
      ],
      "dependencies": [
        "g3-construction"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "g4-construction",
      "title": "g=4: Complete intersection (2,3) invariants",
      "statement": "An admissible smooth model of the following form: a smooth complete intersection of a quadric and a cubic in ℙ⁵ has primitive −K=H, H³=6, Pic=ℤ[H] and ρ=1.",
      "hypotheses": [
        "Original algebraically closed characteristic-zero field, at arbitrary Lean universe u.",
        "A closed immersion into polynomial projective five-space whose actual ideal is the sum of the supplied quadratic and cubic equation ideals.",
        "The two homogeneous forms form a regular sequence and the complete intersection is smooth. The containing quadric may be singular."
      ],
      "conclusion": "An admissible smooth model of the following form: a smooth complete intersection of a quadric and a cubic in ℙ⁵ has primitive −K=H, H³=6, Pic=ℤ[H] and ρ=1.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "E"
      ],
      "family": "index1",
      "details": "For the actual supplied smooth (2,3) complete intersection in polynomial projective five-space, the proof constructs its projective integral threefold geometry and compares its third relative differential forms with O(-1). Its anticanonical sheaf is the actual restricted hyperplane line H, which is ample, has H³ = (−K)³ = 6 and h⁰(H) = 6, and receives every section by restriction of ambient linear forms. H generates the integral Picard group; the numerical Picard number and exact integral index are one, and its conventional genus is four. Smoothness of the containing quadric is not assumed. This is supplied-model verification; recognition of every intrinsic genus-four Fano is a separate open card.",
      "leanDeclarations": [
        "FanoThreefolds.PanelE.GenusFour.modelStatement_proved",
        "FanoThreefolds.PanelE.GenusFour.ModelStatement",
        "FanoThreefolds.PanelE.GenusFour.ExpandedModelStatement"
      ],
      "evidence": [
        {
          "kind": "verification",
          "label": "4 December 2026: public-root build, named and independently expanded arbitrary-universe model types and separate direct Lean replay passed at 8e1c62c; the shared genus-four suite has 48 matching standard-only transitive axiom inventories."
        },
        {
          "label": "Project source and documentation records retained locally.",
          "kind": "source"
        },
        {
          "label": "De Biase–Fatighenti–Tanturri, Fano 3-folds from homogeneous vector bundles over Grassmannians",
          "url": "https://arxiv.org/abs/2009.13382",
          "kind": "literature"
        },
        {
          "label": "Bayer–Kuznetsov–Macrì, Mukai models of Fano varieties",
          "url": "https://arxiv.org/abs/2501.16157",
          "kind": "literature"
        }
      ],
      "caveats": [
        "The ambient quadric is allowed to be singular."
      ],
      "dependencies": [
        "adjunction-interface"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "g4-recognition",
      "title": "g=4: recognise every Fano",
      "statement": "Every smooth projective integral rank-one exact-index-one Fano threefold of genus four, over its original algebraically closed characteristic-zero field, has a complete anticanonical embedding as a smooth scheme-theoretic intersection of a quadric and cubic in ℙ⁵.",
      "hypotheses": [
        "X is a smooth projective integral threefold over an algebraically closed field k of characteristic zero.",
        "Statements are intended at arbitrary Lean universe u unless this node explicitly restricts to ℂ.",
        "The conventional numerical Picard number ρ(X) is one.",
        "Pic(X)=ℤ[H], with H primitive and ample; −K_X = rH.",
        "r=1; g=4.",
        "X is Fano: its actual anticanonical invertible sheaf ω_X⁻¹ is ample."
      ],
      "conclusion": "Every smooth projective integral rank-one exact-index-one Fano threefold of genus four, over its original algebraically closed characteristic-zero field, has a complete anticanonical embedding as a smooth scheme-theoretic intersection of a quadric and cubic in ℙ⁵.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "E"
      ],
      "family": "index1",
      "details": "Verified at arbitrary Lean universe from numerical Picard number one, exact integral index one and anticanonical cube six. The actual complete anticanonical map is a closed immersion over the supplied field, with the correct hyperplane pullback and bijective pullback on complete linear sections. A quadric and cubic form a regular sequence and generate its whole scheme-theoretic image ideal. The degree-two alternative is excluded. The containing quadric and intermediate scheme are allowed to be singular; smoothness is required of the supplied threefold. No embedding, ring-generation or regular-cut conclusion is assumed.",
      "leanDeclarations": [
        "FanoThreefolds.PanelE.LowGenus.genusFourRecognitionStatement_proved"
      ],
      "evidence": [
        {
          "kind": "verification",
          "label": "7 December 2026, accepted checkpoint aa67afb: public import, named and independently expanded arbitrary-universe statements, matching standard-three-axiom inventories and separate direct Lean replay passed."
        }
      ],
      "caveats": [
        "The containing quadric is allowed to be singular. The regular sequence defines the full ideal, and its intersection is smooth because it is the original smooth threefold.",
        "Higher-genus recognition and the full deformation classification remain open."
      ],
      "dependencies": [
        "anticanonical-map",
        "genus-numerics"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "g4-existence",
      "title": "g=4: nonempty smooth model locus",
      "statement": "There is a nonempty parameter locus of admissible smooth genus-4 models with the stated rank-one Fano invariants.",
      "hypotheses": [
        "Original algebraically closed characteristic-zero field, at arbitrary Lean universe u.",
        "Ordered pairs of quadratic and cubic forms in six variables; the parameter space has 21 + 56 = 77 affine coefficients."
      ],
      "conclusion": "There is a nonempty parameter locus of admissible smooth genus-4 models with the stated rank-one Fano invariants.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "E",
        "F"
      ],
      "family": "index1",
      "details": "The actual coefficient space of ordered quadratic and cubic equations contains a nonempty open on which the universal complete intersection is a proper smooth family of relative dimension three. An explicit point is supplied by the sum of all six coordinate squares and the sum of the last five coordinate cubes. Polynomial coefficient specialization identifies the actual fibres and their hyperplane polarizations after field extension. Every point in the stated open gives a regular pair and a smooth nonempty threefold; over algebraically closed extension fields it has the full verified genus-four invariant package. Different pairs may present the same embedded variety. This proves a nonempty model locus, not universal recognition, a moduli-space description or deformation equivalence.",
      "leanDeclarations": [
        "FanoThreefolds.PanelE.GenusFour.Family.locusStatement_proved",
        "FanoThreefolds.PanelE.GenusFour.Family.LocusStatement",
        "FanoThreefolds.PanelE.GenusFour.Family.fiberComparison_proved",
        "FanoThreefolds.PanelE.GenusFour.example_smooth"
      ],
      "evidence": [
        {
          "kind": "verification",
          "label": "4 December 2026: the nonempty affine 77-coefficient open, explicit point, genuine proper smooth relative family and polarized field-extension fibres passed public named/expanded checks and matching normal/direct standard-only audits at 8e1c62c."
        },
        {
          "label": "Project source and documentation records retained locally.",
          "kind": "source"
        },
        {
          "label": "De Biase–Fatighenti–Tanturri, Fano 3-folds from homogeneous vector bundles over Grassmannians",
          "url": "https://arxiv.org/abs/2009.13382",
          "kind": "literature"
        },
        {
          "label": "Bayer–Kuznetsov–Macrì, Mukai models of Fano varieties",
          "url": "https://arxiv.org/abs/2501.16157",
          "kind": "literature"
        }
      ],
      "caveats": [
        "The ambient quadric is allowed to be singular.",
        "The published open is a nonempty locus of admissible models. It is not asserted to be the entire smooth parameter locus or a moduli space, and no deformation-family connectedness is concluded."
      ],
      "dependencies": [
        "g4-construction"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "g5-construction",
      "title": "g=5: Complete intersection (2,2,2) invariants",
      "statement": "An admissible smooth model of the following form: a smooth complete intersection of three quadrics in ℙ⁶ has primitive −K=H, H³=8, Pic=ℤ[H] and ρ=1.",
      "hypotheses": [
        "Original algebraically closed characteristic-zero field, at arbitrary Lean universe u.",
        "A closed immersion into polynomial projective six-space with actual scheme ideal equal to the sum of three quadratic equation ideals.",
        "The three forms constitute a regular sequence and the final complete intersection is smooth. Intermediate cuts may be singular."
      ],
      "conclusion": "An admissible smooth model of the following form: a smooth complete intersection of three quadrics in ℙ⁶ has primitive −K=H, H³=8, Pic=ℤ[H] and ρ=1.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "E"
      ],
      "family": "index1",
      "details": "Every supplied smooth regular intersection of three quadrics in polynomial P6 is an integral projective threefold. Its actual canonical line is O(-1), so the anticanonical sheaf is the ample restricted hyperplane H. It has H³=A³=8, h⁰(H)=7 and all sections are restrictions of ambient linear forms. The integral Picard group is freely generated by H; numerical Picard number and exact integral index are one, and the conventional genus is five. Only the final intersection is assumed smooth. Universal recognition of an arbitrary intrinsic genus-five Fano remains a separate open card.",
      "leanDeclarations": [
        "FanoThreefolds.PanelE.GenusFive.modelStatement_proved",
        "FanoThreefolds.PanelE.GenusFive.ModelStatement",
        "FanoThreefolds.PanelE.GenusFive.ExpandedModelStatement"
      ],
      "evidence": [
        {
          "kind": "verification",
          "label": "5 December 2026: public build, six independently expanded arbitrary-universe checks and separate direct Lean replay passed at 07c2030, with 96 matching standard-only axiom inventories. Accepted public release checkpoint 78f26c0."
        },
        {
          "label": "Project source and documentation records retained locally.",
          "kind": "source"
        },
        {
          "label": "De Biase–Fatighenti–Tanturri, Fano 3-folds from homogeneous vector bundles over Grassmannians",
          "url": "https://arxiv.org/abs/2009.13382",
          "kind": "literature"
        },
        {
          "label": "Bayer–Kuznetsov–Macrì, Mukai models of Fano varieties",
          "url": "https://arxiv.org/abs/2501.16157",
          "kind": "literature"
        }
      ],
      "caveats": [
        "This verifies supplied regular complete-intersection models; it does not prove universal genus-five recognition or identify a deformation class."
      ],
      "dependencies": [
        "adjunction-interface"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "g5-recognition",
      "title": "g=5: recognise every Fano",
      "statement": "Every smooth projective integral rank-one exact-index-one Fano threefold of genus five, over its original algebraically closed characteristic-zero field, has a complete anticanonical embedding as a smooth scheme-theoretic intersection of three quadrics in ℙ⁶.",
      "hypotheses": [
        "X is a smooth projective integral threefold over an algebraically closed field k of characteristic zero.",
        "Statements are intended at arbitrary Lean universe u unless this node explicitly restricts to ℂ.",
        "The conventional numerical Picard number ρ(X) is one.",
        "Pic(X)=ℤ[H], with H primitive and ample; −K_X = rH.",
        "r=1; g=5.",
        "X is Fano: its actual anticanonical invertible sheaf ω_X⁻¹ is ample."
      ],
      "conclusion": "Every smooth projective integral rank-one exact-index-one Fano threefold of genus five, over its original algebraically closed characteristic-zero field, has a complete anticanonical embedding as a smooth scheme-theoretic intersection of three quadrics in ℙ⁶.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "E"
      ],
      "family": "index1",
      "details": "Verified at arbitrary Lean universe from numerical Picard number one, exact integral index one and anticanonical cube eight. The actual complete anticanonical system is a closed immersion over the supplied field, with the correct hyperplane pullback and bijective pullback on complete linear sections. Three quadrics form a regular sequence and generate the entire scheme-theoretic image ideal. The degree-two alternative is excluded using a smooth rational point of its actual putative image, first-jet rank, centered equations and homogenization to a prohibited two-product quadratic relation. On the embedding branch the full ideal is identified by a high-twist Euler comparison. Individual quadrics and intermediate cuts may be singular. No embedding, ring-generation or regular-cut conclusion is assumed.",
      "leanDeclarations": [
        "FanoThreefolds.PanelE.LowGenus.genusFiveRecognitionStatement_proved"
      ],
      "evidence": [
        {
          "kind": "verification",
          "label": "7 December 2026, accepted checkpoint e3c5ec3: public import, named and independently expanded arbitrary-universe statements, matching standard-three-axiom inventories and separate direct Lean replay passed."
        }
      ],
      "caveats": [
        "Individual quadrics and intermediate intersections are allowed to be singular. The resulting regular intersection is smooth because it is identified with the original smooth threefold.",
        "Genus bounds, higher-genus recognition and the full deformation classification remain open."
      ],
      "dependencies": [
        "anticanonical-map",
        "genus-numerics"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "g5-existence",
      "title": "g=5: nonempty smooth model locus",
      "statement": "There is a nonempty parameter locus of admissible smooth genus-5 models with the stated rank-one Fano invariants.",
      "hypotheses": [
        "Original algebraically closed characteristic-zero field, at arbitrary Lean universe u.",
        "Ordered triples of quadratic forms in seven variables, with 3 × 28 = 84 affine coefficients."
      ],
      "conclusion": "There is a nonempty parameter locus of admissible smooth genus-5 models with the stated rank-one Fano invariants.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "E",
        "F"
      ],
      "family": "index1",
      "details": "The actual ordered affine 84-coefficient scheme contains a nonempty open U on which the universal intersection is proper and smooth of relative dimension three. An explicit point is given by the three diagonal quadrics whose coefficients at x_i² are 1, i and i² for i=0,…,6. Specialization identifies the actual intersection fibre and restricted hyperplane polarization after field extension. Membership in U supplies regularity of the triple, nonemptiness and smooth relative dimension three; algebraically closed field fibres have the full genus-five invariant package. The chosen open is not asserted to be the entire smooth locus, a moduli space or a connected deformation family.",
      "leanDeclarations": [
        "FanoThreefolds.PanelE.GenusFive.Family.locusStatement_proved",
        "FanoThreefolds.PanelE.GenusFive.Family.LocusStatement",
        "FanoThreefolds.PanelE.GenusFive.Family.familyFiberComparison",
        "FanoThreefolds.PanelE.GenusFive.example_smooth"
      ],
      "evidence": [
        {
          "kind": "verification",
          "label": "5 December 2026: public build, six independently expanded arbitrary-universe checks and separate direct Lean replay passed at 07c2030, with 96 matching standard-only axiom inventories. Accepted public release checkpoint 78f26c0."
        },
        {
          "label": "Project source and documentation records retained locally.",
          "kind": "source"
        },
        {
          "label": "De Biase–Fatighenti–Tanturri, Fano 3-folds from homogeneous vector bundles over Grassmannians",
          "url": "https://arxiv.org/abs/2009.13382",
          "kind": "literature"
        },
        {
          "label": "Bayer–Kuznetsov–Macrì, Mukai models of Fano varieties",
          "url": "https://arxiv.org/abs/2501.16157",
          "kind": "literature"
        }
      ],
      "caveats": [
        "Different ordered triples may present the same embedded variety. No full smooth-locus equality, universal recognition, moduli identification or deformation connectedness is claimed."
      ],
      "dependencies": [
        "g5-construction"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "g6-construction",
      "title": "g=6: Gushel–Mukai threefold invariants",
      "statement": "Every supplied smooth expected-dimensional quadric section of a three-hyperplane section of the cone over Gr(2,5), in both ordinary and special cases, is projective integral with canonical O(−1), ample anticanonical hyperplane H, H³ = (−K)³ = 10, Pic = Z[H], numerical Picard number one, exact integral index one and genus six.",
      "hypotheses": [
        "Original algebraically closed characteristic-zero field k, at arbitrary Lean universe u.",
        "A supplied closed immersion into P¹⁰ with kernel equal to the literal cone intersection with three independent linear forms and an actual section of the restricted O(2).",
        "The supplied scheme is smooth of dimension three. The linear space may contain the cone vertex or avoid it; both cases are included."
      ],
      "conclusion": "Every supplied smooth expected-dimensional quadric section of a three-hyperplane section of the cone over Gr(2,5), in both ordinary and special cases, is projective integral with canonical O(−1), ample anticanonical hyperplane H, H³ = (−K)³ = 10, Pic = Z[H], numerical Picard number one, exact integral index one and genus six.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "E"
      ],
      "family": "index1",
      "details": "The actual source and all polarization comparisons are retained over the original field. The ordinary branch projects to a mixed Grassmannian quadric section and extends its fixed pencil to a smooth net. The special branch constructs a finite flat rank-two cover of the degree-five direction threefold, with the actual hyperplane pushforward splitting, branch and ramification comparisons. Cohomology reflection identifies the canonical line. Ramification restriction and the norm show that twice each Picard class is pulled back; the integral cube ten then gives the genuine Picard generator and exact index.",
      "leanDeclarations": [
        "FanoThreefolds.PanelE.GenusSix.genusSixConstructionStatement_proved",
        "FanoThreefolds.PanelE.GenusSix.genusSixConstruction_public_expanded"
      ],
      "evidence": [
        {
          "kind": "verification",
          "label": "Accepted dc551c0 on 13 December 2026: all 83 normal module checks, public-library build, named and independently expanded arbitrary-universe public audit and separate direct Lean audit passed. Both endpoint inventories use only propext, Classical.choice and Quot.sound."
        }
      ],
      "caveats": [
        "Supplied invariants, ordinary/special coefficient loci, supplied-family comparison and intrinsic genus-six recognition are separately verified. Final deformation-family classification assembly remains open.",
        "Recorded checks reused pinned cached dependencies. No fresh downloaded-release rebuild, Linux comparator or independently implemented proof-kernel check is claimed."
      ],
      "dependencies": [
        "d5-construction",
        "adjunction-interface",
        "picard-numerical",
        "mathlib-linear"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "g6-recognition",
      "title": "g=6: recognise every Fano",
      "statement": "Every smooth complex rank-one index-one Fano of genus 6 is isomorphic as a polarized variety to an admissible quadric section of a linear section of the cone over Gr(2,5).",
      "hypotheses": [
        "X is smooth projective integral over an algebraically closed characteristic-zero field k, at arbitrary Lean universe.",
        "The actual anticanonical line is ample, numerical Picard number is one and its exact positive integral divisibility index is one.",
        "The anticanonical genus is six. No model, auxiliary bundle, K3 Picard rank, Brill–Noether or general-member premise is supplied."
      ],
      "conclusion": "Every intrinsic smooth projective integral Fano threefold over its original algebraically closed characteristic-zero field, at arbitrary Lean universe, of numerical Picard number one, exact integral index one and genus six has an actual complete anticanonical embedding X → P7 → P10. Three independent linear forms and an ambient quadric cut its entire scheme ideal out of the projective cone over Gr(2,5). The intersection avoids the vertex; the recovered seven-plane either avoids the vertex (ordinary) or contains it with the quadric nonzero there (special). Hyperplane pullback and the full linear-section restriction kernel are proved. No supplied model, auxiliary bundle, K3 Picard rank, Brill–Noether or general-member premise is assumed.",
      "status": "verified",
      "origin": "accepted original-field Lean theorem",
      "panels": [
        "E"
      ],
      "family": "index1",
      "details": "Every intrinsic smooth projective integral Fano threefold over its original algebraically closed characteristic-zero field, at arbitrary Lean universe, of numerical Picard number one, exact integral index one and genus six has an actual complete anticanonical embedding X → P7 → P10. Three independent linear forms and an ambient quadric cut its entire scheme ideal out of the projective cone over Gr(2,5). The intersection avoids the vertex; the recovered seven-plane either avoids the vertex (ordinary) or contains it with the quadric nonzero there (special). Hyperplane pullback and the full linear-section restriction kernel are proved. No supplied model, auxiliary bundle, K3 Picard rank, Brill–Noether or general-member premise is assumed.",
      "leanDeclarations": [
        "FanoThreefolds.PanelE.GenusSixRecognition.genusSixRecognitionStatement_proved",
        "FanoThreefolds.PanelE.GenusSixRecognition.genusSixRecognition_public_expanded"
      ],
      "evidence": [
        {
          "kind": "verification",
          "label": "Accepted at 9157e2d. Genus-six intrinsic recognition passed all 40 ordinary module builds, the public-library root, the named and independently expanded public audit and a separate direct Lean public audit on 21 December 2026. Both public endpoint inventories contain exactly propext, Classical.choice and Quot.sound. Independent adviser review checked 41 accepted source hashes and 82 saved objects and Lake traces; twelve pins and 150 pre-existing worktree entries were preserved. Pinned cached upstream proofs and the same Lean implementation were reused. No fresh downloaded-release build, artifact-cleared task replay, Linux comparator or independently implemented proof-kernel verification is claimed."
        },
        {
          "label": "Iskovskikh–Prokhorov, Fano Varieties (1999)",
          "url": "https://link.springer.com/book/9783540614685",
          "kind": "literature"
        },
        {
          "label": "Bayer–Kuznetsov–Macrì, Mukai models of Fano varieties",
          "url": "https://arxiv.org/abs/2501.16157",
          "kind": "literature"
        }
      ],
      "caveats": [
        "Ordinary and special cases are conclusions of the same intrinsic recognition theorem; these two map cards are two views of that accepted result.",
        "The whole scheme ideal, vertex avoidance and complete linear-section restriction are proved over the original field.",
        "The final classification assembly remains separate; card counts do not measure mathematical effort."
      ],
      "dependencies": [
        "genus-bound",
        "anticanonical-map",
        "shared",
        "g6-construction"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "g6-existence",
      "title": "g=6: nonempty smooth model locus",
      "statement": "The actual 99-parameter ordinary and 96-parameter special Gushel–Mukai coefficient spaces have nonempty open subsets with rational points over every original algebraically closed characteristic-zero field. Every geometric point in these opens gives a smooth genus-six threefold with the required vertex position and full polarized rank-one Fano invariants.",
      "hypotheses": [
        "Original algebraically closed characteristic-zero field k at arbitrary Lean universe u.",
        "The literal affine coefficient schemes of dimensions 99 and 96 for ordinary and special models, respectively.",
        "Every algebraically closed field extension K/k and every geometric coefficient tuple in the specified open subset are covered."
      ],
      "conclusion": "The actual 99-parameter ordinary and 96-parameter special Gushel–Mukai coefficient spaces have nonempty open subsets with rational points over every original algebraically closed characteristic-zero field. Every geometric point in these opens gives a smooth genus-six threefold with the required vertex position and full polarized rank-one Fano invariants.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "E",
        "F"
      ],
      "family": "index1",
      "details": "The proof works on the literal projective cone over Gr(2,5). It uses ten cone charts and coefficient elimination to obtain a dense open where the fibres are geometrically smooth of dimension three. The ordinary locus excludes the vertex from the linear space. The special locus contains the vertex in the linear space but has a nonzero vertex-square coefficient, so the quadric section avoids it. Rational coefficient tuples exist over the original field. The accepted ordinary and special construction theorem then transfers the canonical, anticanonical, Picard, numerical-rank and exact-index package.",
      "leanDeclarations": [
        "FanoThreefolds.PanelE.GenusSix.Existence.genusSixExistenceStatement_proved",
        "FanoThreefolds.PanelE.GenusSix.Existence.genusSixExistence_public_expanded"
      ],
      "evidence": [
        {
          "kind": "verification",
          "label": "Accepted 2e10948 on 13 December 2026. Genus-six ordinary and special coefficient-open existence passed 16 source-matched normal task checks, the public-root build, named and independently expanded public audit and separate direct Lean audit on 13 December 2026. Both public inventories are exactly propext, Classical.choice and Quot.sound; all twelve pins are unchanged."
        }
      ],
      "caveats": [
        "This proves the coefficient opens and supplied invariant package in both presentations. Intrinsic genus-six recognition and supplied-family comparison are separately accepted; final classification assembly remains open.",
        "Saved checks reuse pinned cached upstream dependencies; no new downloaded-release rebuild or independently implemented proof-kernel audit is claimed."
      ],
      "dependencies": [
        "g6-construction"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "g7-construction",
      "title": "g=7: Spinor linear section invariants",
      "statement": "Every supplied smooth expected-dimensional seven-hyperplane section of the split spinor tenfold OGr₊(5,10) ⊂ P15 over the original algebraically closed characteristic-zero field is projective integral, with canonical O(−1), ample anticanonical hyperplane H, H³ = (−K)³ = 12, Pic = Z[H], numerical Picard number one, exact index one and genus seven.",
      "hypotheses": [
        "Original algebraically closed characteristic-zero field k, at arbitrary Lean universe u.",
        "The literal ten-Cartan-quadric scheme, identified with the positive component of the split orthogonal Grassmannian in its half-spin embedding.",
        "Seven hyperplanes with supplied smooth scheme-theoretic cut of dimension three."
      ],
      "conclusion": "Every supplied smooth expected-dimensional seven-hyperplane section of the split spinor tenfold OGr₊(5,10) ⊂ P15 over the original algebraically closed characteristic-zero field is projective integral, with canonical O(−1), ample anticanonical hyperplane H, H³ = (−K)³ = 12, Pic = Z[H], numerical Picard number one, exact index one and genus seven.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "E"
      ],
      "family": "index1",
      "details": "Sixteen polynomial affine charts identify the actual spinor tenfold. The integral hyperplane boundary generates its Picard group; chart volume transitions compute canonical O(−8). An explicit finite étale ten-hyperplane slice has length twelve. Recombined smooth flags transfer degree, adjunction and Picard restriction to the supplied threefold. The positive-component comparison is checked for actual families over test schemes, as well as field charts.",
      "leanDeclarations": [
        "FanoThreefolds.PanelE.GenusSeven.genusSevenConstructionStatement_proved",
        "FanoThreefolds.PanelE.GenusSeven.genusSevenConstruction_public_expanded",
        "FanoThreefolds.PanelE.GenusSeven.Orthogonal.spinorIdeal_identifies_positive_orthogonal_grassmannian"
      ],
      "evidence": [
        {
          "kind": "verification",
          "label": "Accepted source 3860658: 100 selected closure checks, canonical public-root build, named/expanded arbitrary-universe statements and separate direct Lean public audit passed on 12 December 2026. Three matching standard-only axiom inventories."
        }
      ],
      "caveats": [
        "This is the supplied smooth-model theorem. Nonempty parameter existence is verified separately at g7-existence. Intrinsic recognition and connected deformation-family classification remain open. Historical checks reuse pinned cached dependencies; no fresh downloaded-source rebuild is claimed."
      ],
      "dependencies": [],
      "alternativeDependencies": []
    },
    {
      "id": "g7-recognition",
      "title": "g=7: recognise every Fano",
      "statement": "Every intrinsic numerical-rank-one, exact-index-one genus-seven Fano has its complete anticanonical split spinor linear-section presentation over its original field.",
      "hypotheses": [
        "X is a smooth projective integral threefold over an algebraically closed characteristic-zero field k, at arbitrary Lean universe.",
        "The actual anticanonical line is ample, numerical Picard number is one and its exact positive integral divisibility index is one.",
        "The anticanonical genus is seven. No embedding, supplied model, auxiliary bundle, K3 Picard rank, Brill-Noether or general-member premise is assumed."
      ],
      "conclusion": "The complete anticanonical embedding X → P8 factors through an actual linear P8 → P15 defined by seven independent original-field forms. The whole image ideal is the native split spinor ideal plus these forms. The hyperplane pullback is anticanonical; P8 sections restrict bijectively and P15 sections surject with exactly the seven-form-span kernel.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "E"
      ],
      "family": "index1",
      "details": "Every intrinsic smooth projective genus-seven Fano threefold over its original algebraically closed characteristic-zero field at arbitrary universe, under numerical Picard number one and exact integral index one: complete anticanonical P8 embedding, linear P8 in P15 with seven independent forms, entire native spinor section ideal, actual hyperplane inverse-canonical line and complete section restrictions with exact seven-form kernel.",
      "leanDeclarations": [
        "FanoThreefolds.PanelE.GenusSevenRecognition.genusSevenRecognitionStatement_proved",
        "FanoThreefolds.PanelE.GenusSevenRecognition.genusSevenRecognition_public_expanded"
      ],
      "evidence": [
        {
          "kind": "verification",
          "label": "Accepted at 0ce5510 after independent review. Genus-seven intrinsic recognition passed all 36 ordinary task-module builds, the public-library root, the named and independently expanded public audit and a separate direct Lean public audit on 19 December 2026. Both public endpoint inventories use exactly propext, Classical.choice and Quot.sound. The adviser independently reviewed 37 accepted source hashes and 74 saved objects and Lake traces; all twelve pins and 150 pre-existing worktree entries were preserved. Cached pinned upstream proofs and the same Lean implementation were reused. No fresh downloaded-release build, artifact-cleared task replay, Linux comparator or independently implemented proof-kernel verification is claimed."
        },
        {
          "label": "Iskovskikh–Prokhorov, Fano Varieties (1999)",
          "url": "https://link.springer.com/book/9783540614685",
          "kind": "literature"
        },
        {
          "label": "Bayer–Kuznetsov–Macrì, Mukai models of Fano varieties",
          "url": "https://arxiv.org/abs/2501.16157",
          "kind": "literature"
        }
      ],
      "caveats": [
        "Applies over the original field at arbitrary universe under the stated intrinsic hypotheses.",
        "All individual recognition branches are accepted. Exhaustive model coverage and final seventeen-family classification still need assembly endpoints.",
        "The entire native Cartan-quadratic ideal and all complete-section comparisons are retained.",
        "The textbook includes detailed genus-six, genus-eight, genus-nine and genus-twelve recognition proofs. A dedicated genus-seven textbook exposition remains to be added; its accepted Lean proof is in the source release."
      ],
      "dependencies": [],
      "alternativeDependencies": [
        "mukai-route",
        "projection-route"
      ]
    },
    {
      "id": "g7-existence",
      "title": "g=7: nonempty smooth model locus",
      "statement": "Over every original algebraically closed characteristic-zero field, the actual affine 112-coefficient space of seven half-spin hyperplanes contains an open with an original-field rational tuple. Every stated geometric tuple in the open gives seven independent forms, a nonempty smooth three-dimensional Cartan spinor section and its full polarized genus-seven invariants.",
      "hypotheses": [
        "Original algebraically closed characteristic-zero field k, at arbitrary Lean universe u.",
        "The actual coefficient scheme Spec k[cᵢⱼ], with 7 × 16 = 112 coefficients and literal Cartan spinor fibres.",
        "Geometric-point conclusion for the stated algebraically closed characteristic-zero extension fields at the retained universe."
      ],
      "conclusion": "Over every original algebraically closed characteristic-zero field, the actual affine 112-coefficient space of seven half-spin hyperplanes contains an open with an original-field rational tuple. Every stated geometric tuple in the open gives seven independent forms, a nonempty smooth three-dimensional Cartan spinor section and its full polarized genus-seven invariants.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "E",
        "F"
      ],
      "family": "index1",
      "details": "Universal coefficient forms specialize to the literal Cartan intersections. Relative Jacobian minors define local smooth charts; properness removes the image of their bad complement. Regular coordinate-row shortening supplies a smooth witness, coefficient minors impose independence, and projective intersection ensures nonemptiness. The supplied-model theorem gives the full anticanonical, Picard and numerical package.",
      "leanDeclarations": [
        "FanoThreefolds.PanelE.GenusSeven.Existence.genusSevenExistenceStatement_proved",
        "FanoThreefolds.PanelE.GenusSeven.Existence.genusSevenExistence_public_expanded"
      ],
      "evidence": [
        {
          "kind": "verification",
          "label": "Accepted c249cc9 on 12 December 2026: 105 normal closure checks, public-root build, named/expanded arbitrary-universe statements and separate direct public audit passed. Both transitive axiom inventories use only the standard three."
        }
      ],
      "caveats": [
        "This proves parameter existence and the invariant-bearing geometric fibres. Intrinsic recognition and connected deformation-family classification remain separate open obligations. Historical checks reuse cached pinned dependencies; no fresh downloaded-release build is claimed."
      ],
      "dependencies": [
        "g7-construction"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "g8-construction",
      "title": "g=8: Gr(2,6) linear section invariants",
      "statement": "Every supplied smooth three-dimensional scheme cut out in projective fourteen-space by the fifteen Gr(2,6) Plücker quadrics and five independent linear forms is an integral projective Fano threefold with canonical sheaf O(-1), anticanonical H, H³=(-K)³=14, Pic=Z[H], numerical Picard number one, exact index one and genus eight.",
      "hypotheses": [
        "Original algebraically closed characteristic-zero field k, at arbitrary Lean universe u.",
        "A closed immersion into P14, with entire scheme-theoretic ideal equal to the fifteen literal Plücker quadrics plus five independent linear forms.",
        "The supplied scheme is smooth over k and has dimension three."
      ],
      "conclusion": "Every supplied smooth three-dimensional scheme cut out in projective fourteen-space by the fifteen Gr(2,6) Plücker quadrics and five independent linear forms is an integral projective Fano threefold with canonical sheaf O(-1), anticanonical H, H³=(-K)³=14, Pic=Z[H], numerical Picard number one, exact index one and genus eight.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "E"
      ],
      "family": "index1",
      "details": "The actual Grassmannian charts and a smooth regular flag give adjunction and integral Picard restriction. An explicit eight-hyperplane section has coordinate algebra k[t]/(t^14+3t^7+1), of dimension fourteen; regular-flag intersection comparison gives the cube. Positive degree on an actual proper curve proves the Picard generator has infinite order and identifies numerical rank. The primitive anticanonical class gives exact index one.",
      "leanDeclarations": [
        "FanoThreefolds.PanelE.API20261208.GenusEight.genusEightConstructionStatement_proved"
      ],
      "evidence": [
        {
          "kind": "verification",
          "label": "Accepted source 2b20778: exact named/expanded statement checks, public import, separate direct Lean audit and recorded fresh task replay; permitted standard-only transitive axioms."
        }
      ],
      "caveats": [
        "This is the supplied-model invariant theorem. The nonempty smooth parameter open is verified separately at g8-existence. Intrinsic recognition and the remaining connected deformation-family classification are separate."
      ],
      "dependencies": [],
      "alternativeDependencies": []
    },
    {
      "id": "g8-recognition",
      "title": "g=8: recognise every Fano",
      "statement": "Every intrinsic numerical-rank-one, exact-index-one genus-eight Fano has its complete anticanonical Grassmannian linear-section presentation over its original field.",
      "hypotheses": [
        "X is a smooth projective integral threefold over an algebraically closed field k of characteristic zero, at arbitrary Lean universe u.",
        "The actual anticanonical invertible sheaf is ample.",
        "The conventional numerical Picard number is one.",
        "The greatest positive integral divisibility of the actual anticanonical Picard class is exactly one.",
        "The anticanonical genus is eight. No embedding, supplied model or auxiliary bundle is assumed."
      ],
      "conclusion": "The complete anticanonical embedding X → P9 factors through an actual linear P9 → P14. Its full scheme ideal is the fifteen Pluecker quadrics plus five independent original-field linear forms. The hyperplane line is anticanonical; P9 sections restrict bijectively and P14 sections surject with exactly the five-form-span kernel.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "E"
      ],
      "family": "index1",
      "details": "Intrinsic genus-eight recognition is proved over the original algebraically closed characteristic-zero field at arbitrary universe: every smooth projective integral Fano threefold of numerical Picard number one, exact integral index one and genus eight has its complete anticanonical embedding in P9, followed by a linear P9 in P14 defined by five independent original-field forms. The entire image ideal is the fifteen literal Pluecker quadrics plus these forms, with the native Grassmannian ideal comparison. The actual pulled-back hyperplane line is anticanonical. P9 section restriction is bijective; P14 restriction is surjective with exactly the five-form-span kernel. No supplied model, Mukai bundle, K3 Picard-rank or Brill-Noether premise is used.",
      "leanDeclarations": [
        "FanoThreefolds.PanelE.GenusEightRecognition.genusEightRecognitionStatement_proved",
        "FanoThreefolds.PanelE.GenusEightRecognition.genusEightRecognition_public_expanded"
      ],
      "evidence": [
        {
          "kind": "verification",
          "label": "Accepted at 96384b0 on 17 December 2026. Genus-eight intrinsic recognition passed all 51 source-matched ordinary task-module builds, the public-library build, named and independently expanded arbitrary-universe public audit and a separate direct Lean public audit on 17 December 2026. Both endpoint inventories and the selected expansion contain exactly propext, Classical.choice and Quot.sound. The accepted 52-source closure includes the public audit; 104 saved objects and traces were independently reviewed. All twelve pins and 150 pre-existing worktree entries were preserved. Cached pinned upstream proofs and the same Lean implementation were reused. Publication reuses this saved evidence and does not establish a fresh downloaded-release build or an independently implemented proof-kernel check."
        },
        {
          "label": "Iskovskikh–Prokhorov, Fano Varieties (1999)",
          "url": "https://link.springer.com/book/9783540614685",
          "kind": "literature"
        },
        {
          "label": "Bayer–Kuznetsov–Macrì, Mukai models of Fano varieties",
          "url": "https://arxiv.org/abs/2501.16157",
          "kind": "literature"
        }
      ],
      "caveats": [
        "The proof constructs a point projection and reconstructs the Pfaffian equations; it proves this genus-eight case without establishing the whole possible projection route.",
        "No general Mukai-bundle theorem or K3 Picard-rank or Brill-Noether conclusion is asserted.",
        "This recognition result combines with separately accepted supplied-model invariants, existence and connectedness; it does not complete the seventeen-family classification."
      ],
      "dependencies": [
        "genus-bound",
        "anticanonical-map",
        "shared",
        "g8-construction"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "g8-existence",
      "title": "g=8: nonempty smooth model locus",
      "statement": "Over every algebraically closed characteristic-zero field k, an open in the actual affine 75-coefficient space of five ordered hyperplanes contains a k-rational point. Every stated algebraically closed field-valued point in that open gives five independent forms and a nonempty smooth three-dimensional literal Gr(2,6) Plücker cut with the full rank-one, exact-index-one, degree-fourteen genus-eight Fano invariant package.",
      "hypotheses": [
        "Original algebraically closed characteristic-zero field k at arbitrary Lean universe u.",
        "The actual affine scheme Spec k[a_ij] with 5 × 15 = 75 coefficients.",
        "Every stated algebraically closed characteristic-zero extension K/k and coefficient point in the constructed open. No supplied smoothness or nonemptiness premise."
      ],
      "conclusion": "Over every algebraically closed characteristic-zero field k, an open in the actual affine 75-coefficient space of five ordered hyperplanes contains a k-rational point. Every stated algebraically closed field-valued point in that open gives five independent forms and a nonempty smooth three-dimensional literal Gr(2,6) Plücker cut with the full rank-one, exact-index-one, degree-fourteen genus-eight Fano invariant package.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "E",
        "F"
      ],
      "family": "index1",
      "details": "Three regular shortenings of the accepted explicit eight-hyperplane finite slice produce five independent Jacobian-regular forms over k. Universal chart equations and Jacobian minors establish relative smoothness near the entire fibre. Proper-image avoidance, the open image of the smooth locus and the independence-minor open give the required coefficient open. Literal Cartesian fibre comparison and the accepted construction theorem supply all invariants.",
      "leanDeclarations": [
        "FanoThreefolds.PanelE.Claude20261209.GenusEight.genusEightExistenceStatement_proved"
      ],
      "evidence": [
        {
          "kind": "verification",
          "label": "Accepted source b520acd: canonical public import, named/expanded arbitrary-universe statements and separate direct Lean audit passed. The complete task also passed a separate artifact-cleared replay; transitive axioms are the standard three."
        }
      ],
      "caveats": [
        "Intrinsic recognition of every genus-eight Fano and the remaining connected deformation-family classification are separate open goals. The theorem does not assert the full seventeen-family classification."
      ],
      "dependencies": [
        "g8-construction"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "g9-construction",
      "title": "g=9: LGr(3,6) linear section invariants",
      "statement": "Over the original algebraically closed characteristic-zero field, every supplied smooth expected-dimensional threefold cut of literal LGr(3,6) ⊂ P13 by three independent hyperplanes is projective integral, has canonical sheaf O(-1), ample anticanonical hyperplane class H, H³ = (−K)³ = 16, Pic = Z[H], numerical Picard number one, exact index one and genus nine.",
      "hypotheses": [
        "Original algebraically closed characteristic-zero field k, at arbitrary Lean universe u.",
        "The literal Plücker Lagrangian Grassmannian LGr(3,6) in polynomial projective thirteen-space.",
        "Three independent hyperplanes whose scheme-theoretic cut is supplied smooth of the expected dimension three."
      ],
      "conclusion": "Over the original algebraically closed characteristic-zero field, every supplied smooth expected-dimensional threefold cut of literal LGr(3,6) ⊂ P13 by three independent hyperplanes is projective integral, has canonical sheaf O(-1), ample anticanonical hyperplane class H, H³ = (−K)³ = 16, Pic = Z[H], numerical Picard number one, exact index one and genus nine.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "E"
      ],
      "family": "index1",
      "details": "Eight symplectic exchange charts give the actual Grassmannian a smooth integral six-dimensional structure. Its boundary divisor computes Picard generation and chart Jacobians give canonical O(-4). An explicit finite étale six-hyperplane slice has length sixteen. Smooth flags transfer its degree, adjunction and Picard restriction to every supplied smooth threefold cut.",
      "leanDeclarations": [
        "FanoThreefolds.PanelE.GenusNine.genusNineConstructionStatement_proved",
        "FanoThreefolds.PanelE.GenusNine.genusNineConstruction_public_expanded"
      ],
      "evidence": [
        {
          "kind": "verification",
          "label": "Accepted source d8c7be4: ordinary canonical closure, public-root build, named/expanded arbitrary-universe statements and separate direct Lean audit passed on 11 December 2026. Both endpoint axiom inventories are the standard three."
        }
      ],
      "caveats": [
        "This is the supplied smooth-model theorem. The nonempty smooth coefficient open and original-field witness are verified separately at g9-existence. Intrinsic recognition and the remaining connected deformation-family classification remain open."
      ],
      "dependencies": [],
      "alternativeDependencies": []
    },
    {
      "id": "g9-recognition",
      "title": "g=9: recognise every Fano",
      "statement": "Every intrinsic numerical-rank-one, exact-index-one genus-nine Fano has its complete anticanonical Lagrangian Grassmannian section presentation over its original field.",
      "hypotheses": [
        "X is a smooth projective integral threefold over an algebraically closed field k of characteristic zero, at arbitrary Lean universe.",
        "The actual anticanonical line is ample; numerical Picard number is one.",
        "The exact positive integral divisibility index of its actual anticanonical Picard class is one, and its anticanonical genus is nine.",
        "No embedding, supplied model, auxiliary bundle, K3 Picard rank, Brill-Noether or general-member premise is supplied."
      ],
      "conclusion": "The complete anticanonical embedding X → P10 factors through an actual linear P10 → P13 defined by three independent original-field forms. Its entire scheme ideal is the native primitive Pluecker Lagrangian Grassmannian ideal plus these forms. The hyperplane pullback is anticanonical; P10 sections restrict bijectively, and P13 sections surject with exactly the three-form-span kernel.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "E"
      ],
      "family": "index1",
      "details": "Intrinsic genus-nine recognition is proved over the original algebraically closed characteristic-zero field at arbitrary universe. Numerical Picard number one, exact integral index one and genus nine give the complete anticanonical P10 embedding and a linear P10 in P13 defined by three independent forms. The entire image ideal is the native Lagrangian Grassmannian ideal plus these forms. The actual hyperplane pullback is inverse canonical; P10 section restriction is bijective, and P13 restriction is surjective with exactly the three-form-span kernel. No supplied model, auxiliary bundle, K3 Picard-rank, Brill-Noether or general-member premise is used.",
      "leanDeclarations": [
        "FanoThreefolds.PanelE.GenusNineRecognition.genusNineRecognitionStatement_proved",
        "FanoThreefolds.PanelE.GenusNineRecognition.genusNineRecognition_public_expanded"
      ],
      "evidence": [
        {
          "kind": "verification",
          "label": "Accepted at d5227af on 18 December 2026. Genus-nine recognition passed all 51 ordinary task-module builds, the public-root build, named and independently expanded public audit and a separate direct Lean audit on 18 December 2026. Both public endpoint inventories and the selected expansion use exactly propext, Classical.choice and Quot.sound. The adviser reviewed 52 accepted source hashes and 104 saved objects/traces, all twelve pins and preservation of 150 prior worktree entries. Cached pinned upstream proofs and the same Lean implementation were reused; no fresh downloaded-release build, Linux comparator or independently implemented proof-kernel verification is claimed."
        },
        {
          "label": "Iskovskikh–Prokhorov, Fano Varieties (1999)",
          "url": "https://link.springer.com/book/9783540614685",
          "kind": "literature"
        },
        {
          "label": "Bayer–Kuznetsov–Macrì, Mukai models of Fano varieties",
          "url": "https://arxiv.org/abs/2501.16157",
          "kind": "literature"
        }
      ],
      "caveats": [
        "Applies to every input satisfying the stated intrinsic hypotheses, over the original field at arbitrary universe.",
        "All individual recognition branches are accepted; the full seventeen-family classification still needs assembly endpoints."
      ],
      "dependencies": [
        "genus-bound",
        "anticanonical-map",
        "shared",
        "g9-construction"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "g9-existence",
      "title": "g=9: nonempty smooth model locus",
      "statement": "Over every original algebraically closed characteristic-zero field k, an open in the actual affine 42-coefficient scheme of three primitive Plücker hyperplanes contains a k-rational point. Every stated algebraically closed extension-field tuple in the open gives independent forms, a nonempty smooth three-dimensional literal LGr(3,6) cut, the anticanonical hyperplane, both cubes sixteen, Pic = Z[H], numerical Picard number one, exact index one and genus nine.",
      "hypotheses": [
        "Original algebraically closed characteristic-zero field k, at arbitrary Lean universe u.",
        "The actual affine coefficient scheme Spec k[a_ij], with 3 × 14 = 42 coordinates.",
        "Every stated algebraically closed characteristic-zero extension K/k and tuple whose coefficient point lies in the constructed open. Smoothness and nonemptiness are outputs."
      ],
      "conclusion": "Over every original algebraically closed characteristic-zero field k, an open in the actual affine 42-coefficient scheme of three primitive Plücker hyperplanes contains a k-rational point. Every stated algebraically closed extension-field tuple in the open gives independent forms, a nonempty smooth three-dimensional literal LGr(3,6) cut, the anticanonical hyperplane, both cubes sixteen, Pic = Z[H], numerical Picard number one, exact index one and genus nine.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "E",
        "F"
      ],
      "family": "index1",
      "details": "Literal Cartesian fibre comparison and the open of nonvanishing coefficient minors identify the actual cuts and independence. Eleven regular shortenings of the fourteen coordinate forms give an original-field regular triple. Projective intersection and proper-image arguments prove nonemptiness. Relative Jacobian charts, avoidance of the bad closed image and the open image of the smooth locus give the required coefficient open. The accepted construction theorem supplies the polarized invariants.",
      "leanDeclarations": [
        "FanoThreefolds.PanelE.GenusNine.Existence.genusNineExistenceStatement_proved",
        "FanoThreefolds.PanelE.GenusNine.Existence.genusNineExistence_public_expanded"
      ],
      "evidence": [
        {
          "kind": "verification",
          "label": "Accepted source be2b6b9: 81 ordinary selected checks, canonical public import, named/expanded arbitrary-universe audit and separate direct Lean audit passed on 11 December 2026. Both endpoint inventories use only the standard three axioms."
        }
      ],
      "caveats": [
        "Intrinsic recognition of every genus-nine Fano and the remaining connected deformation-family classification are separate open goals. This result does not prove the full seventeen-family classification."
      ],
      "dependencies": [
        "g9-construction"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "g10-construction",
      "title": "g=10: G₂ linear section invariants",
      "statement": "Every supplied smooth three-dimensional section of the literal split adjoint G₂ model in P¹³ by two independent hyperplanes has canonical O(−1), ample anticanonical hyperplane H, H³ = (−K)³ = 18, Pic = Z[H], numerical Picard number one and exact integral index one, hence genus ten.",
      "hypotheses": [
        "Original algebraically closed characteristic-zero field k at arbitrary Lean universe u.",
        "A supplied closed immersion X into P¹³ over k whose actual kernel is the literal split adjoint G₂ section ideal for two linearly independent hyperplanes.",
        "The supplied structure morphism is smooth and X has dimension three."
      ],
      "conclusion": "Every supplied smooth three-dimensional section of the literal split adjoint G₂ model in P¹³ by two independent hyperplanes has canonical O(−1), ample anticanonical hyperplane H, H³ = (−K)³ = 18, Pic = Z[H], numerical Picard number one and exact integral index one, hence genus ten.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "E"
      ],
      "family": "index1",
      "details": "The scheme is defined by the split contraction and its literal Pfaffian equations, followed by the supplied two hyperplanes. The proof compares the actual supplied scheme, structure morphism and polarization with that section over the original field, proves the ambient chart and smooth-flag geometry, and transfers canonical, Picard and degree comparisons to the supplied smooth expected-dimensional section.",
      "leanDeclarations": [
        "FanoThreefolds.PanelE.GenusTen.genusTenConstructionStatement_proved",
        "FanoThreefolds.PanelE.GenusTen.genusTenConstruction_public_expanded"
      ],
      "evidence": [
        {
          "kind": "verification",
          "label": "Accepted 3409713 on 13 December 2026. Genus-ten supplied split adjoint G₂ linear-section construction passed 40 source-matched normal task-module checks, the public-root build, the named and independently expanded arbitrary-universe public audit, and separate direct Lean audit on 13 December 2026. Both public inventories contain exactly propext, Classical.choice and Quot.sound, and all twelve pins are unchanged."
        }
      ],
      "caveats": [
        "The full supplied-model invariant theorem and the nonempty smooth coefficient-open existence theorem are verified in separate boxes. Intrinsic recognition and connected deformation-family classification remain open.",
        "Every final check must have guard exit zero; the earlier interrupted inner Lake success is excluded from acceptance. Historical cached checks do not constitute an artifact-cleared or downloaded-release rebuild."
      ],
      "dependencies": [
        "adjunction-interface",
        "picard-numerical",
        "mathlib-linear"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "g10-recognition",
      "title": "g=10: recognise every Fano",
      "statement": "Every intrinsic numerical-rank-one, exact-index-one genus-ten Fano has its complete anticanonical split adjoint G₂ linear-section presentation over its original field.",
      "hypotheses": [
        "X is a smooth projective integral threefold over an algebraically closed field k of characteristic zero, at arbitrary Lean universe.",
        "The actual anticanonical line is ample and numerical Picard number is one.",
        "The exact positive integral divisibility index of its actual anticanonical Picard class is one, and its anticanonical genus is ten.",
        "No embedding, supplied model, auxiliary bundle, K3 Picard rank, Brill-Noether or general-member premise is supplied."
      ],
      "conclusion": "The complete anticanonical embedding X → P11 factors through an actual linear P11 → P13 defined by two independent original-field forms. The whole image ideal is the native split adjoint G₂ ideal plus these forms. The hyperplane pullback is anticanonical; P11 sections restrict bijectively and P13 sections surject with exactly the two-form-span kernel.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "E"
      ],
      "family": "index1",
      "details": "Every smooth projective integral Fano threefold over its original algebraically closed characteristic-zero field, at arbitrary Lean universe, with numerical Picard number one, exact integral anticanonical divisibility index one and genus ten has its complete anticanonical P11 embedding followed by an actual linear P11 in P13 cut out by two independent original-field forms. The entire image ideal is the native split adjoint G2 ideal (the literal restricted Pluecker quadrics) plus these forms. The actual hyperplane pullback is anticanonical, P11 section restriction is bijective, and P13 restriction is surjective with exactly the two-form-span kernel. No supplied model, auxiliary bundle, K3 Picard-rank, Brill-Noether or general-member premise.",
      "leanDeclarations": [
        "FanoThreefolds.PanelE.GenusTenRecognition.genusTenRecognitionStatement_proved",
        "FanoThreefolds.PanelE.GenusTenRecognition.genusTenRecognition_public_expanded"
      ],
      "evidence": [
        {
          "kind": "verification",
          "label": "Accepted at aba6606 after independent review. Genus-ten intrinsic recognition passed all 47 ordinary task-module builds, the public-library root, the named and independently expanded public audit and a separate direct Lean public audit on 18 December 2026. Both public endpoint inventories use exactly propext, Classical.choice and Quot.sound. The adviser independently reviewed 48 accepted source hashes and 96 saved objects and Lake traces; all twelve pins and 150 pre-existing worktree entries were preserved. Cached pinned upstream proofs and the same Lean implementation were reused; no fresh downloaded-release build, whole-task artifact-cleared replay, Linux comparator or independently implemented proof-kernel verification is claimed."
        },
        {
          "label": "Iskovskikh–Prokhorov, Fano Varieties (1999)",
          "url": "https://link.springer.com/book/9783540614685",
          "kind": "literature"
        },
        {
          "label": "Bayer–Kuznetsov–Macrì, Mukai models of Fano varieties",
          "url": "https://arxiv.org/abs/2501.16157",
          "kind": "literature"
        }
      ],
      "caveats": [
        "Applies to every input satisfying the stated intrinsic hypotheses, over the original field at arbitrary universe.",
        "All individual recognition branches and exhaustive model coverage are accepted. Intrinsic deformation-family certificates are accepted; the final public quotient/cardinality theorem remains separate.",
        "The native adjoint model uses thirty-five literal restricted Pluecker forms; their linear independence is not assumed.",
        "The textbook includes detailed genus-six, genus-eight, genus-nine and genus-twelve recognition proofs. A dedicated genus-ten textbook exposition remains to be added; its accepted Lean proof is in the source release."
      ],
      "dependencies": [
        "genus-bound",
        "anticanonical-map",
        "shared",
        "g10-construction"
      ],
      "alternativeDependencies": [
        "mukai-route",
        "projection-route"
      ]
    },
    {
      "id": "g10-existence",
      "title": "g=10: nonempty smooth model locus",
      "statement": "The actual affine space of dimension 28 of ordered pairs of hyperplanes of the split adjoint G₂ model has a nonempty open with a rational point over every original algebraically closed characteristic-zero field, at arbitrary Lean universe. Every geometric tuple on this open gives an independent pair and a nonempty smooth threefold with the full polarized genus-ten Fano invariants.",
      "hypotheses": [
        "Original algebraically closed characteristic-zero field k, at arbitrary Lean universe u.",
        "The actual affine coefficient scheme for two ordered linear forms on the 14 homogeneous coordinates of the accepted split adjoint G₂ model."
      ],
      "conclusion": "The actual affine space of dimension 28 of ordered pairs of hyperplanes of the split adjoint G₂ model has a nonempty open with a rational point over every original algebraically closed characteristic-zero field, at arbitrary Lean universe. Every geometric tuple on this open gives an independent pair and a nonempty smooth threefold with the full polarized genus-ten Fano invariants.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "E",
        "F"
      ],
      "family": "index1",
      "details": "The proof works with 28 coefficients for the two hyperplanes. A nonzero first-minor condition gives independence. Six affine charts give nonzero coefficient polynomials excluding critical points; their product defines an open with a rational point over the original field. Every geometric member is nonempty and smooth of dimension three. The accepted supplied-model construction transfers the actual polarization, canonical and anticanonical sheaves, cube eighteen, integral Picard generator, numerical rank one and exact index one.",
      "leanDeclarations": [
        "FanoThreefolds.PanelE.GenusTen.Existence.genusTenExistenceStatement_proved",
        "FanoThreefolds.PanelE.GenusTen.Existence.genusTenExistence_public_expanded"
      ],
      "evidence": [
        {
          "kind": "verification",
          "label": "Accepted at 0758ca0 on 14 December 2026, 02:03 GMT. Genus-ten coefficient-open existence passed twelve source-matched normal task-module builds, the public-root build, the named and independently expanded public audit, and a separate direct Lean audit on 14 December 2026. Both public inventories contain exactly propext, Classical.choice and Quot.sound; all twelve pins and 150 pre-existing worktree entries were preserved."
        },
        {
          "label": "De Biase–Fatighenti–Tanturri, Fano 3-folds from homogeneous vector bundles over Grassmannians",
          "url": "https://arxiv.org/abs/2009.13382",
          "kind": "literature"
        },
        {
          "label": "Bayer–Kuznetsov–Macrì, Mukai models of Fano varieties",
          "url": "https://arxiv.org/abs/2501.16157",
          "kind": "literature"
        }
      ],
      "caveats": [
        "This verifies existence of a nonempty smooth coefficient open and the full invariant package for its geometric members. Intrinsic genus-ten recognition and connected deformation-family classification remain separate boxes.",
        "The recorded normal builds and direct audit use the same Lean implementation and cached pinned upstream objects; publication does not rerun the proofs."
      ],
      "dependencies": [
        "g10-construction"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "g12-construction",
      "title": "g=12: Net-of-forms model invariants",
      "statement": "Every supplied smooth three-dimensional common-isotropic Plücker locus of a geometrically rank-six net of alternating forms on a seven-dimensional space, over its original algebraically closed characteristic-zero field at arbitrary Lean universe, has canonical sheaf O(−1), ample anticanonical hyperplane H, both cubes twenty-two, integral Picard group ℤ[H], numerical Picard number one and exact integral index one, hence genus twelve.",
      "hypotheses": [
        "Original algebraically closed characteristic-zero field k, at arbitrary Lean universe u.",
        "A net of alternating forms such that every nonzero linear combination has rank six after every specified algebraically closed extension.",
        "The supplied scheme has exactly the common-isotropic ideal in the literal Plücker Grassmannian model, and is smooth of dimension three."
      ],
      "conclusion": "Every supplied smooth three-dimensional common-isotropic Plücker locus of a geometrically rank-six net of alternating forms on a seven-dimensional space, over its original algebraically closed characteristic-zero field at arbitrary Lean universe, has canonical sheaf O(−1), ample anticanonical hyperplane H, both cubes twenty-two, integral Picard group ℤ[H], numerical Picard number one and exact integral index one, hence genus twelve.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "E"
      ],
      "family": "index1",
      "details": "The proof identifies the literal global Plücker contractions with the nine local alternating pairings on charts. For an explicit smooth integral reference member it establishes the Picard generator and computes the cube twenty-two through three regular hyperplane cuts and a finite coordinate algebra of dimension twenty-two. Volume-form comparisons give the reference canonical bundle. A pencil and the actual smooth proper family comparisons transport the polarized conclusions to the supplied member, retaining the original field and arbitrary universe.",
      "leanDeclarations": [
        "FanoThreefolds.PanelE.GenusTwelve.genusTwelveConstructionStatement_proved",
        "FanoThreefolds.PanelE.GenusTwelve.genusTwelveConstruction_public_expanded"
      ],
      "evidence": [
        {
          "kind": "verification",
          "label": "Accepted at a4399ed on 14 December 2026, 09:06 GMT. Genus-twelve supplied-model construction passed all 46 source-matched normal task-module builds, the public-root build, the named and independently expanded public audit, and a separate direct Lean audit on 14 December 2026. Both endpoint inventories contain exactly propext, Classical.choice and Quot.sound; all twelve pins and 150 pre-existing worktree entries were preserved."
        },
        {
          "label": "De Biase–Fatighenti–Tanturri, Fano 3-folds from homogeneous vector bundles over Grassmannians",
          "url": "https://arxiv.org/abs/2009.13382",
          "kind": "literature"
        },
        {
          "label": "Bayer–Kuznetsov–Macrì, Mukai models of Fano varieties",
          "url": "https://arxiv.org/abs/2501.16157",
          "kind": "literature"
        }
      ],
      "caveats": [
        "The geometric rank-six condition holds for every nonzero net combination after the specified algebraically closed field extensions. Smoothness and dimension three are supplied-model hypotheses.",
        "Nonempty parameter-locus existence is now separately verified. Intrinsic recognition and connected deformation-family classification remain separate boxes.",
        "The public build and direct audit use the same Lean implementation and pinned cached upstream objects. No separate Linux comparator or independently implemented proof kernel is asserted."
      ],
      "dependencies": [],
      "alternativeDependencies": []
    },
    {
      "id": "g12-recognition",
      "title": "g=12: recognise every Fano",
      "statement": "Every intrinsic numerical-rank-one exact-index-one genus-twelve Fano is its complete anticanonical isotropic-three-plane scheme for an admissible alternating net over the original field.",
      "hypotheses": [
        "X is a smooth projective integral threefold over an algebraically closed characteristic-zero field k, at arbitrary Lean universe.",
        "The actual anticanonical line is ample, numerical Picard number is one and its exact positive integral divisibility index is one.",
        "The anticanonical genus is twelve. No supplied net, model, auxiliary bundle, K3 Picard rank, Brill–Noether or general-member premise is assumed."
      ],
      "conclusion": "An actual admissible net of three alternating forms on k⁷ has geometric rank six for every nonzero combination. The complete anticanonical X → P13 factors through a linear P13 → P209 in the native ordered Plücker model, with 196 independent equations spanning alternation and all 21 contractions. The whole scheme image is the common isotropic locus, with the anticanonical hyperplane pullback and exact complete-section restrictions.",
      "status": "verified",
      "origin": "accepted original-field Lean theorem",
      "panels": [
        "E"
      ],
      "family": "index1",
      "details": "Every intrinsic smooth projective integral numerical-Picard-one exact-integral-index-one genus-twelve Fano threefold over its original algebraically closed characteristic-zero field at arbitrary universe. Construct an actual admissible net of three alternating forms on a seven-dimensional space, a whole-scheme polarized identification with its native common isotropic three-plane locus in the existing Grassmannian model, the actual anticanonical Plucker hyperplane pullback, complete section comparisons and full native ideal equality. No supplied-net/model, auxiliary bundle, K3 Picard rank, Brill-Noether or general-member premise.",
      "leanDeclarations": [
        "FanoThreefolds.PanelE.GenusTwelveRecognition.genusTwelveRecognitionStatement_proved",
        "FanoThreefolds.PanelE.GenusTwelveRecognition.genusTwelveRecognition_public_expanded"
      ],
      "evidence": [
        {
          "kind": "verification",
          "label": "Accepted at 3043fb4. Genus-twelve intrinsic recognition passed all 61 ordinary task-module builds, the public-library root, the named and independently expanded public audit and a separate direct Lean public audit on 20 December 2026. Both public endpoint inventories use exactly propext, Classical.choice and Quot.sound. Independent adviser review checked 62 accepted source hashes and 124 saved objects and Lake traces; all twelve pins and 150 pre-existing worktree entries were preserved. Cached pinned upstream proofs and the same Lean implementation were reused. No fresh downloaded-release build, artifact-cleared task replay, Linux comparator or independently implemented proof-kernel verification is claimed."
        },
        {
          "label": "Iskovskikh–Prokhorov, Fano Varieties (1999)",
          "url": "https://link.springer.com/book/9783540614685",
          "kind": "literature"
        },
        {
          "label": "Bayer–Kuznetsov–Macrì, Mukai models of Fano varieties",
          "url": "https://arxiv.org/abs/2501.16157",
          "kind": "literature"
        }
      ],
      "caveats": [
        "The scheme identification, geometric admissibility and complete-section comparisons are all conclusions over the original field.",
        "The ordered ambient coordinates give P209; after alternation they recover the usual exterior-power P34. The 196-dimensional kernel includes the 21 independent contractions.",
        "Genus-six recognition and exhaustive rank-one model coverage are accepted. Intrinsic family certificates are accepted; the final public quotient/cardinality theorem remains open.",
        "The updated textbook explains the reconstruction, smoothness propagation and connectedness argument. Saved Lean evidence was reviewed; no fresh clean build or independent proof kernel is claimed."
      ],
      "dependencies": [],
      "alternativeDependencies": [
        "mukai-route",
        "projection-route"
      ]
    },
    {
      "id": "g12-existence",
      "title": "g=12: nonempty smooth model locus",
      "statement": "Over every original algebraically closed characteristic-zero field at arbitrary Lean universe, the affine 63-dimensional coefficient scheme of three ordered alternating forms on a seven-dimensional space has a nonempty open with an original-field rational witness. Every geometric tuple in this open remains rank-six admissible under further field extension and its common-isotropic Plücker fibre is a nonempty smooth integral Fano threefold with anticanonical hyperplane, cube twenty-two, integral Picard group ℤ[H], numerical Picard number one, exact index one and genus twelve.",
      "hypotheses": [
        "Original algebraically closed characteristic-zero field k, at arbitrary Lean universe u."
      ],
      "conclusion": "Over every original algebraically closed characteristic-zero field at arbitrary Lean universe, the affine 63-dimensional coefficient scheme of three ordered alternating forms on a seven-dimensional space has a nonempty open with an original-field rational witness. Every geometric tuple in this open remains rank-six admissible under further field extension and its common-isotropic Plücker fibre is a nonempty smooth integral Fano threefold with anticanonical hyperplane, cube twenty-two, integral Picard group ℤ[H], numerical Picard number one, exact index one and genus twelve.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "E",
        "F"
      ],
      "family": "index1",
      "details": "The literal affine coefficient space has 63 coordinates, recording the independent entries of three alternating seven-by-seven matrices. Rank-locus elimination and the explicit reference minors give an admissible open containing a rational reference tuple. The actual smooth proper family identifies the geometric Plücker fibres and supplies their nonemptiness and dimension three. The accepted supplied-model theorem then gives the full polarized genus-twelve package for every geometric member.",
      "leanDeclarations": [
        "FanoThreefolds.PanelE.GenusTwelve.Existence.genusTwelveExistenceStatement_proved",
        "FanoThreefolds.PanelE.GenusTwelve.Existence.genusTwelveExistence_public_expanded"
      ],
      "evidence": [
        {
          "kind": "verification",
          "label": "Accepted at dd7761c on 14 December 2026, 11:49 GMT. Genus-twelve parameter existence passed all 12 source-matched normal task-module builds, the public-root build, the named and independently expanded public audit, and a separate direct Lean audit on 14 December 2026. Both endpoint inventories contain exactly propext, Classical.choice and Quot.sound; all twelve pins and 150 pre-existing worktree entries were preserved."
        },
        {
          "label": "De Biase–Fatighenti–Tanturri, Fano 3-folds from homogeneous vector bundles over Grassmannians",
          "url": "https://arxiv.org/abs/2009.13382",
          "kind": "literature"
        },
        {
          "label": "Bayer–Kuznetsov–Macrì, Mukai models of Fano varieties",
          "url": "https://arxiv.org/abs/2501.16157",
          "kind": "literature"
        }
      ],
      "caveats": [
        "This proves a nonempty open of actual smooth models, including an original-field rational witness. Intrinsic recognition, connected deformation-family comparison and exhaustion are separate boxes.",
        "The public build and separate direct audit use the same Lean implementation and cached pinned upstream objects. No independently implemented proof kernel or Linux comparator is claimed."
      ],
      "dependencies": [
        "g12-construction"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "deformation-relation",
      "title": "A precise deformation-equivalence relation",
      "statement": "The finite-chain relation generated by actual smooth proper Fano families over connected separated finite-type bases and isomorphisms over the original field is an equivalence. Actual rational fibres and their base changes satisfy the comparison rules; every intrinsic genus-three member is equivalent to an actual quartic.",
      "hypotheses": [
        "The original field k is algebraically closed of characteristic zero, at arbitrary Lean universe u.",
        "Objects retain their actual schemes and structure maps to Spec(k).",
        "A family link uses a smooth proper morphism over a connected separated finite-type k-base and over-field isomorphisms from its actual rational fibres.",
        "Every k-rational fibre is a smooth projective integral Fano threefold; numerical Picard, index and genus labels are not imposed in the definition."
      ],
      "conclusion": "The finite-chain relation generated by actual smooth proper Fano families over connected separated finite-type bases and isomorphisms over the original field is an equivalence. Actual rational fibres and their base changes satisfy the comparison rules; every intrinsic genus-three member is equivalent to an actual quartic.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "F"
      ],
      "family": "deformation",
      "details": "Finite chains admit length zero, reversal and concatenation. Over-field isomorphisms transport the intrinsic canonical sheaf and ampleness. Composing Cartesian squares compares actual fibres after base change; smoothness and properness are stable under pullback. The package proves the least-equivalence universal property and applies the accepted genus-three geometric family to obtain a quartic representative.",
      "leanDeclarations": [
        "FanoThreefolds.PanelF.API20261208.deformationRelationStatement_proved"
      ],
      "evidence": [
        {
          "kind": "verification",
          "label": "Accepted source 2a06fe9: fresh task replay, public-root import, named/expanded arbitrary-universe audit and separate direct Lean invocation; matching transitive axioms propext, Classical.choice and Quot.sound."
        }
      ],
      "caveats": [
        "The relation is defined on ambient schemes over k and used on Fano members. Its family condition quantifies over k-rational fibres of the original-field base.",
        "Numerical deformation invariance is now separately verified. Connectedness of the whole quartic locus, one deformation class per label and the final seventeen-family count remain open."
      ],
      "dependencies": [
        "g3-special"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "deformation-invariants",
      "title": "Picard, index and degree/genus deformation invariance",
      "statement": "For the actual finite-chain deformation relation, a Fano member remains Fano and its numerical Picard number, all integral anticanonical divisibilities, exact Fano index, anticanonical volume and corresponding degree/genus labels are preserved.",
      "hypotheses": [
        "Original algebraically closed characteristic-zero field k, at arbitrary Lean universe u.",
        "A smooth projective integral Fano threefold X and an actual deformation chain X ~ Z.",
        "Family links use the accepted smooth proper Fano-family relation over connected separated finite-type k-bases; no numerical-rank-one assumption."
      ],
      "conclusion": "For the actual finite-chain deformation relation, a Fano member remains Fano and its numerical Picard number, all integral anticanonical divisibilities, exact Fano index, anticanonical volume and corresponding degree/genus labels are preserved.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "F"
      ],
      "family": "deformation",
      "details": "Actual H2(O) vanishing extends finite sets of integral Picard classes over a completed base; simultaneous finite-type descent retains both fibre projection identities. Curve-cover, restriction-kernel and finite-class transport arguments compare ranks and integral divisibility. Relative anticanonical volume and finite-chain assembly give the complete invariant theorem.",
      "leanDeclarations": [
        "FanoThreefolds.PanelF.Claude20261208.deformationInvariantsStatement_proved"
      ],
      "evidence": [
        {
          "kind": "verification",
          "label": "Accepted source 2b20778: exact named/expanded statement checks, public import, separate direct Lean audit and recorded fresh task replay; permitted standard-only transitive axioms."
        }
      ],
      "caveats": [
        "The family predicate quantifies over rational fibres of the original-field base. Equal labels do not imply deformation equivalence. Occurrence, exhaustion and connectedness within a label remain separate."
      ],
      "dependencies": [
        "deformation-relation"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "all-existence",
      "title": "Every one of the 17 labels occurs",
      "statement": "Every one of the seventeen conventional numerical labels is realized over each original algebraically closed characteristic-zero field, at arbitrary Lean universe, by an actual smooth projective integral rank-one Fano threefold in the stated model. The theorem retains all seventeen individual existence or nonempty model-family certificates, exact integral index and anticanonical volume r³d, including both genus-six presentation loci.",
      "hypotheses": [
        "Original algebraically closed characteristic-zero field k, at arbitrary Lean universe u."
      ],
      "conclusion": "Every one of the seventeen conventional numerical labels is realized over each original algebraically closed characteristic-zero field, at arbitrary Lean universe, by an actual smooth projective integral rank-one Fano threefold in the stated model. The theorem retains all seventeen individual existence or nonempty model-family certificates, exact integral index and anticanonical volume r³d, including both genus-six presentation loci.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "F"
      ],
      "family": "deformation",
      "details": "The literal seventeen-key list has cardinality seventeen: indices four and three, five index-two degrees and ten index-one genera. The proof constructs the concrete witnesses in projective space, the quadric, weighted sextic, double covers, complete intersections and the six higher-genus section models. Common adapters identify the actual integral anticanonical Picard divisibility, numerical Picard rank and cubic intersection on the original structure morphisms; the same witnesses realize every listed key.",
      "leanDeclarations": [
        "FanoThreefolds.PanelF.AllLabelsExistence.allLabelsExistenceStatement_proved",
        "FanoThreefolds.PanelF.AllLabelsExistence.allLabelsExistence_public_expanded"
      ],
      "evidence": [
        {
          "kind": "verification",
          "label": "Accepted at e4e578a on 14 December 2026, 15:43 GMT. All-label existence passed 13 source-matched normal task-module builds, the public-root build, named and independently expanded public audits, transitive standard-three axiom inventories and separate direct Lean replay on 14 December 2026. All twelve dependency pins and 150 pre-existing worktree entries were preserved."
        },
        {
          "label": "Iskovskikh–Prokhorov, Fano Varieties (1999)",
          "url": "https://link.springer.com/book/9783540614685",
          "kind": "literature"
        }
      ],
      "caveats": [
        "The theorem proves actual occurrence and retains the existing individual family certificates. It does not assert exhaustion of all rank-one Fanos or connectedness of every model family.",
        "Different presentations of one numerical branch do not add numerical labels. Genus eleven is absent from the explicit list; nonexistence in genus eleven is a separate theorem.",
        "The normal build and separate direct audit use the same Lean implementation and cached pinned upstream objects. No independently implemented proof-kernel or Linux comparison is claimed."
      ],
      "dependencies": [
        "p3-construction",
        "quadric-construction",
        "d1-existence",
        "d2-existence",
        "cubic-existence",
        "quadrics-existence",
        "d5-existence",
        "g2-existence",
        "g3-existence",
        "g4-existence",
        "g5-existence",
        "g6-existence",
        "g7-existence",
        "g8-existence",
        "g9-existence",
        "g10-existence",
        "g12-existence",
        "quadrics-construction"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "special-family-comparison",
      "title": "Connect special and ordinary presentations",
      "statement": "Every pair of supplied smooth genus-three quartic or double-quadric models is deformation equivalent within genus three; every pair of supplied smooth ordinary or special genus-six Gushel–Mukai models is deformation equivalent within genus six. Both comparisons use actual smooth proper Fano families over connected separated finite-type bases, with rational fibre identifications over the original algebraically closed characteristic-zero field at arbitrary Lean universe.",
      "hypotheses": [
        "Original algebraically closed characteristic-zero field k, at arbitrary Lean universe u.",
        "Any two supplied admissible smooth quartic/double-quadric models in genus three, or any two smooth dimension-three cone-section models in genus six; the genus-six quadric is a section on its actual linear space."
      ],
      "conclusion": "Every pair of supplied smooth genus-three quartic or double-quadric models is deformation equivalent within genus three; every pair of supplied smooth ordinary or special genus-six Gushel–Mukai models is deformation equivalent within genus six. Both comparisons use actual smooth proper Fano families over connected separated finite-type bases, with rational fibre identifications over the original algebraically closed characteristic-zero field at arbitrary Lean universe.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "F"
      ],
      "family": "deformation",
      "details": "The genus-three proof combines the accepted double-quadric bridge with the smooth quartic parameter-family comparison. In genus six an arbitrary quadratic section on the three-hyperplane space is lifted while preserving its actual ideal. A pencil through the two supplied cone intersections admits a smooth proper family over a connected open containing both marked rational endpoints. Rank minors, incidence charts, smoothness and fibre kernels are checked on that open; every rational fibre has the Fano condition. Every supplied endpoint is retained.",
      "leanDeclarations": [
        "FanoThreefolds.PanelF.SpecialFamilyComparison.specialFamilyComparisonStatement_proved",
        "FanoThreefolds.PanelF.SpecialFamilyComparison.specialFamilyComparison_public_expanded"
      ],
      "evidence": [
        {
          "kind": "verification",
          "label": "Accepted at d088bd8 on 14 December 2026. Special-presentation comparison passed all 18 source-matched normal task-module builds, the public-root build, named and independently expanded public audit, matching transitive standard-three axiom inventories and a separate direct Lean replay on 14 December 2026. All twelve pins and 150 protected worktree entries were preserved."
        },
        {
          "label": "Iskovskikh–Prokhorov, Fano Varieties (1999)",
          "url": "https://link.springer.com/book/9783540614685",
          "kind": "literature"
        }
      ],
      "caveats": [
        "This compares every supplied presentation within each indicated genus. It does not prove intrinsic genus-six recognition, compare different genera or exhaust all rank-one Fanos.",
        "The normal build and separate direct audit use the same Lean implementation and cached pinned upstream objects. No independently implemented proof kernel or Linux comparator is claimed."
      ],
      "dependencies": [
        "deformation-relation",
        "g3-special",
        "g6-construction",
        "g6-existence"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "connected-families",
      "title": "One deformation class per label",
      "statement": "For each of the seventeen numerical branches, the complete supplied-model predicate is inhabited, every supplied member has the actual smooth projective integral rank-one Fano package, and any two supplied members are deformation equivalent through actual smooth proper Fano families over their original algebraically closed characteristic-zero field, at arbitrary Lean universe. Both genus-three quartic/double-quadric and ordinary/special genus-six presentations are included.",
      "hypotheses": [
        "Original algebraically closed characteristic-zero field k, at arbitrary Lean universe u.",
        "Any two admissible supplied smooth models in the same one of the seventeen numerical branches. All supplied members are covered, not only a chosen witness or an existence subopen."
      ],
      "conclusion": "For each of the seventeen numerical branches, the complete supplied-model predicate is inhabited, every supplied member has the actual smooth projective integral rank-one Fano package, and any two supplied members are deformation equivalent through actual smooth proper Fano families over their original algebraically closed characteristic-zero field, at arbitrary Lean universe. Both genus-three quartic/double-quadric and ordinary/special genus-six presentations are included.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "F"
      ],
      "family": "deformation",
      "details": "Actual parameter-family and fibre-scheme comparisons cover the projective, hypersurface, complete-intersection, cyclic/weighted-cover and homogeneous-section branches. Connected-family arguments retain the marked rational endpoints and the Fano condition on every rational fibre. The accepted special-presentation comparisons connect both genus-three alternatives and ordinary/special genus-six inputs.",
      "leanDeclarations": [
        "FanoThreefolds.PanelF.ConnectedFamilies.connectedFamiliesStatement_proved",
        "FanoThreefolds.PanelF.ConnectedFamilies.connectedFamilies_public_expanded"
      ],
      "evidence": [
        {
          "kind": "verification",
          "label": "Accepted at c817fde on 14 December 2026. All-branch model-family connectedness passed all 18 source-matched normal task-module builds, the public-root build, named and independently expanded public audit, matching transitive standard-three axiom inventories and a separate direct Lean replay on 14 December 2026. All twelve pins and 150 protected worktree entries were preserved."
        },
        {
          "label": "Iskovskikh–Prokhorov, Fano Varieties (1999)",
          "url": "https://link.springer.com/book/9783540614685",
          "kind": "literature"
        }
      ],
      "caveats": [
        "This proves connectedness of all supplied model branches. Intrinsic genus bounds, all recognition branches and exhaustive rank-one model coverage are separately accepted. The intrinsic certificate connecting all inputs with the actual deformation relation is accepted; the final public quotient/cardinality theorem remains open.",
        "The normal build and separate direct audit use the same Lean implementation and cached pinned upstream objects. No independently implemented proof kernel or Linux comparator is claimed."
      ],
      "dependencies": [
        "deformation-relation",
        "special-family-comparison",
        "all-existence"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "exhaustion",
      "title": "Every rank-one Fano reaches a listed model",
      "statement": "Every intrinsic rank-one Fano threefold has its derived exact index and an actual polarized model in one of the seventeen numerical branches.",
      "hypotheses": [
        "X is smooth projective integral of dimension three over its original algebraically closed characteristic-zero field, at arbitrary Lean universe.",
        "Its actual anticanonical line is ample and its actual numerical Picard number is one. No generator, index or model is supplied."
      ],
      "conclusion": "Every smooth projective integral Fano threefold of numerical Picard number one over its original algebraically closed characteristic-zero field, at arbitrary Lean universe, has an exact positive integral index r between one and four, an actual primitive ample Picard generator H and an anticanonical tensor-power comparison. The same X and H have an actual polarized projective-space or smooth-quadric presentation at indices four or three; one of the five complete index-two model presentations with degree H³ in 1–5; or one of the ten complete index-one genus presentations. Both genus-three alternatives, ordinary and special genus-six models and the varying genus-twelve net are retained. No index, polarization, model, bundle, K3 condition or general-member hypothesis is supplied.",
      "status": "verified",
      "origin": "accepted original-field Lean theorem",
      "panels": [
        "F"
      ],
      "family": "deformation",
      "details": "Every smooth projective integral Fano threefold of numerical Picard number one over its original algebraically closed characteristic-zero field, at arbitrary Lean universe, has an exact positive integral index r between one and four, an actual primitive ample Picard generator H and an anticanonical tensor-power comparison. The same X and H have an actual polarized projective-space or smooth-quadric presentation at indices four or three; one of the five complete index-two model presentations with degree H³ in 1–5; or one of the ten complete index-one genus presentations. Both genus-three alternatives, ordinary and special genus-six models and the varying genus-twelve net are retained. No index, polarization, model, bundle, K3 condition or general-member hypothesis is supplied.",
      "leanDeclarations": [
        "FanoThreefolds.PanelF.RankOneExhaustion.rankOneExhaustionStatement_proved",
        "FanoThreefolds.PanelF.RankOneExhaustion.rankOneExhaustion_public_expanded"
      ],
      "evidence": [
        {
          "kind": "verification",
          "label": "Exhaustive rank-one model coverage is accepted at 5c89fff on 21 December 2026. All 14 recorded checks passed: six staged checks on five modules (the proof was checked twice), five ordinary task builds and three final public-root, expanded public-audit and separate direct Lean checks. Independent review matched six accepted source hashes, twelve saved objects/traces, all fourteen successful receipts and log hashes, twelve pins and 150 protected worktree entries. Both endpoint inventories use only propext, Classical.choice and Quot.sound. Saved evidence and the same Lean implementation with pinned cached upstream proofs are reused; no fresh downloaded-release build or independently implemented proof kernel is claimed."
        },
        {
          "label": "Iskovskikh–Prokhorov, Fano Varieties (1999)",
          "url": "https://link.springer.com/book/9783540614685",
          "kind": "literature"
        }
      ],
      "caveats": [
        "The exact index and primitive ample polarization are outputs, with the actual anticanonical tensor comparison.",
        "Model exhaustion is proved. Identifying the seventeen numerical labels with seventeen deformation-equivalence classes remains a separate endpoint."
      ],
      "dependencies": [
        "rank-reduction",
        "high-index",
        "index-two",
        "index-one"
      ],
      "alternativeDependencies": []
    },
    {
      "id": "distinct-labels",
      "title": "Different labels are not deformation equivalent",
      "statement": "Fano threefolds with different actual Picard/index/degree labels cannot be deformation equivalent. The conventional rank-one keys (4,1), (3,2), (2,d) for 1≤d≤5 and (1,2g−2) for g∈{2,…,10,12} form a set of cardinality seventeen and are pairwise separated whenever their geometric members are supplied.",
      "hypotheses": [
        "Original algebraically closed characteristic-zero field k, at arbitrary Lean universe u.",
        "Actual Fano members with numerical labels defined from their actual Picard number, exact integral index and anticanonical volume."
      ],
      "conclusion": "Fano threefolds with different actual Picard/index/degree labels cannot be deformation equivalent. The conventional rank-one keys (4,1), (3,2), (2,d) for 1≤d≤5 and (1,2g−2) for g∈{2,…,10,12} form a set of cardinality seventeen and are pairwise separated whenever their geometric members are supplied.",
      "status": "verified",
      "origin": "project",
      "panels": [
        "F"
      ],
      "family": "deformation",
      "details": "Deformation invariance transports each label. Uniqueness of numerical Picard number, greatest positive anticanonical divisor and volume, with nonzero index cancelling r³, forces equality. The seventeen-key cardinality is a separate finite computation. For index one the stored second key is volume 2g−2, not genus g.",
      "leanDeclarations": [
        "FanoThreefolds.PanelF.Claude20261208.distinctLabelsStatement_proved"
      ],
      "evidence": [
        {
          "kind": "verification",
          "label": "Accepted source 2b20778: exact named/expanded statement checks, public import, separate direct Lean audit and recorded fresh task replay; permitted standard-only transitive axioms."
        }
      ],
      "caveats": [
        "Counting numerical keys does not prove that all keys occur, that they exhaust all Fano threefolds, or that one key is one connected deformation class."
      ],
      "dependencies": [
        "deformation-invariants"
      ],
      "alternativeDependencies": []
    }
  ],
  "references": [
    {
      "id": "IP99",
      "title": "Iskovskikh–Prokhorov, Fano Varieties (1999)",
      "url": "https://link.springer.com/book/9783540614685"
    },
    {
      "id": "DFT22",
      "title": "De Biase–Fatighenti–Tanturri, Fano 3-folds from homogeneous vector bundles over Grassmannians",
      "url": "https://arxiv.org/abs/2009.13382"
    },
    {
      "id": "BKM-bundles",
      "title": "Bayer–Kuznetsov–Macrì, Mukai bundles on Fano threefolds",
      "url": "https://arxiv.org/abs/2402.07154"
    },
    {
      "id": "BKM-models",
      "title": "Bayer–Kuznetsov–Macrì, Mukai models of Fano varieties",
      "url": "https://arxiv.org/abs/2501.16157"
    },
    {
      "id": "Stacks-0EL6",
      "title": "Stacks Project, algebraization along an ample divisor, Tag 0EL6",
      "url": "https://stacks.math.columbia.edu/tag/0EL6"
    }
  ]
};
