/* Curated mathematical support, not literal kernel dependency edges. */
window.NEGATIVITY_GRAPH = {
  "meta": {
    "title": "The Negativity Lemma proof map",
    "scope": "The proved projective birational reverse-effectivity implication for normal varieties and Q-Cartier rational Weil divisors, together with its conventional projective Euler-nef formulation.",
    "snapshot": "2026-12-01T07:23:37.502929+00:00 · accepted source snapshot",
    "checkpoint": "d4f1148f6e9c6b75cd64518b9e7478647aa4d5a9",
    "fieldScope": "The two final theorems hold over an arbitrary field, at arbitrary Lean universe and in arbitrary dimension. No algebraic closure, perfection, characteristic-zero, smoothness or surface assumption is added. Individual ingredients retain the hypotheses displayed in their cards.",
    "versionPins": {
      "Lean": "v4.35.0",
      "Mathlib": "56a005855ea17e0b0958f73ec801ae140b0a1679",
      "AxiomMath/Stacks": "5ed82d14634e8d9576bb844c7bd4e3da66d450e7"
    },
    "limitations": [
      "This is a curated mathematical proof map, not an exhaustive extraction of Lean constants or a live agent monitor.",
      "Arrows identify selected mathematical support for the conclusion. They need not equal literal module imports, and a single arrow does not assert that one ingredient alone implies the theorem.",
      "The main theorem is the approved projective reverse-effectivity implication. Broader proper nonprojective and other literature formulations are separate from its proved scope.",
      "Conditional intermediate lemmas keep their genuine hypotheses. The final theorem discharges its geometric crossing and connected-fiber obligations rather than assuming them.",
      "Actual curves in residue-field fibers, genuine Cartier-associated sheaf pullbacks, arbitrary singular curves and positive Q-Cartier index scaling are part of the formalization.",
      "The conventional-projectivity implication and projective closed-fiber Euler-nef comparison are proved. The reverse comparison of projectivity definitions and an unrestricted proper-curve Euler comparison remain separate optional interfaces.",
      "The accepted proof uses connected fibers via pinned Stein factorization and an actual two-point curve. It does not use resolution of singularities, an assumed negative-definite exceptional matrix, or reduction to surfaces.",
      "Exact final types and transitive axiom lists were checked in Lean for this map. The project records an earlier complete 697-module build; this map update does not claim a new full rebuild.",
      "Recorded and fresh axiom audits use only propext, Classical.choice and Quot.sound. The Linux-sandbox SHEAF comparator remains unavailable on this macOS setup; an independent checker run is not claimed.",
      "Verified definitions are identified as definitions in their cards. Verification of a definition is not a proof of its mathematical consequences.",
      "Box counts describe this graph decomposition, not equal units of effort or a percentage of mathematical completion. Open extensions are not missing premises of the proved projective theorem."
    ],
    "updatedAt": "2026-12-01T07:23:37.502929+00:00"
  },
  "panels": [
    {
      "id": "A",
      "shortTitle": "The proved theorem",
      "title": "The projective Negativity Lemma",
      "description": "For a projective birational morphism f:Y→X of normal varieties, a Q-Cartier divisor D with −D relatively nef and f_*D≥0 satisfies D≥0. Both the approved theorem and its conventional Euler-nef formulation are proved."
    },
    {
      "id": "B",
      "shortTitle": "Divisors and curve degree",
      "title": "Genuine divisor and curve-degree interfaces",
      "description": "Rational Weil divisors, honest Cartier multiples, actual invertible-sheaf pullbacks and choice-independent normalized degree. These foundations also cover singular curves and curves contained in divisor support."
    },
    {
      "id": "C",
      "shortTitle": "Birational reductions",
      "title": "From a negative coefficient to a principal boundary",
      "description": "Normal-base descent, the ordinary birational pushforward, exceptional negative coefficients and a denominator-cleared effective boundary. A support crossing then gives the contradiction with relative nefness."
    },
    {
      "id": "D",
      "shortTitle": "Contracted-curve geometry",
      "title": "An actual contracted curve crossing the boundary",
      "description": "Connected residue-field fibers, support on both sides, two closed points and a genuine integral curve of dimension one. This supplies the all-dimensional geometric obligation used by the final proof."
    },
    {
      "id": "E",
      "shortTitle": "Conventional formulation",
      "title": "Projectivity and Euler-degree semantics",
      "description": "Conventional projectivity supplies the project interface and effective-Cartier tensor decompositions on closed fiber curves. The resulting Euler-degree comparison identifies the nef predicate and yields the conventional final theorem."
    },
    {
      "id": "F",
      "shortTitle": "Optional extensions",
      "title": "Separate comparisons and broader variants",
      "description": "These interfaces and generalizations lie beyond the completed approved projective theorem. Their open status does not indicate a gap in either proved effectivity statement."
    }
  ],
  "references": [
    {
      "id": "KM3.39",
      "title": "Kollár–Mori, Birational Geometry of Algebraic Varieties, Lemma 3.39 — the project formalizes the approved projective reverse-effectivity implication."
    },
    {
      "id": "Mathlib",
      "title": "Mathlib — pinned Lean 4 mathematical library",
      "url": "https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679"
    },
    {
      "id": "StacksLean",
      "title": "AxiomMath/Stacks — pinned formal scheme, divisor, curve and Stein-factorization results",
      "url": "https://github.com/AxiomMath/Stacks/tree/5ed82d14634e8d9576bb844c7bd4e3da66d450e7"
    }
  ],
  "nodes": [
    {
      "id": "geom-birational-function-fields",
      "title": "Actual birational function-field map",
      "statement": "The given birational morphism identifies the function fields and pulls each nonzero regular base section to a genuine nonzero source rational function, regular on the chart preimage.",
      "hypotheses": [
        "Y and X are integral schemes.",
        "The given morphism is birational via an actual dense-open partial isomorphism.",
        "The base section is nonzero on a nonempty open."
      ],
      "conclusion": "The source rational function agrees with every actual pulled base stalk germ.",
      "status": "verified",
      "origin": "project",
      "details": "This supplies the function used in the principal adjustment. It is attached to the given morphism, rather than a separately assumed field isomorphism.",
      "leanDeclarations": [
        "Negativity.birationalMorphism_functionFieldEquiv",
        "Negativity.birational_baseSection_rational_ne_zero",
        "Negativity.birational_baseSection_rational_stalkMap",
        "Negativity.birational_baseSection_rational_regular"
      ],
      "caveats": [],
      "dependencies": [],
      "panels": [
        "C"
      ],
      "alternativeDependencies": [],
      "evidence": [
        {
          "label": "Exact declarations and their transitive axioms checked in Lean on 1 December 2026. Detailed source and verification records are retained locally.",
          "kind": "verification summary"
        }
      ]
    },
    {
      "id": "geom-normal-codim-one",
      "title": "Isomorphism near each target prime divisor",
      "statement": "A proper birational morphism onto a normal locally Noetherian integral scheme is an isomorphism over an affine neighborhood of every codimension-one target point.",
      "hypotheses": [
        "Y and X are integral.",
        "X is locally Noetherian and all its local rings are integrally closed.",
        "The morphism is proper and birational."
      ],
      "conclusion": "Every target prime divisor has a codimension-one source lift, and its ordinary birational pushforward coefficient is preserved.",
      "status": "verified",
      "origin": "project",
      "details": "The proof obtains a finite neighborhood from Zariski Main and then uses finite birational normality. This is the strict-transform input for both coefficient reduction and horizontal-support incidence.",
      "leanDeclarations": [
        "Negativity.birationalMorphism_codimOne_exists_affineIsoNeighborhood",
        "Negativity.birational_codimOne_source_point",
        "Negativity.pushforwardCycle_apply_codimOne_birational"
      ],
      "caveats": [],
      "dependencies": [
        "geom-birational-function-fields"
      ],
      "panels": [
        "C"
      ],
      "alternativeDependencies": [],
      "evidence": [
        {
          "label": "Exact declarations and their transitive axioms checked in Lean on 1 December 2026. Detailed source and verification records are retained locally.",
          "kind": "verification summary"
        }
      ]
    },
    {
      "id": "geom-negative-exceptional",
      "title": "Negative coefficients are exceptional",
      "statement": "If the birational pushforward of D is effective, every negative source coefficient belongs to a prime divisor whose image is not codimension one.",
      "hypotheses": [
        "A proper birational morphism of integral schemes has normal locally Noetherian target.",
        "D is a rational Weil divisor.",
        "The pushforward cycle is coefficientwise effective."
      ],
      "conclusion": "Effectivity of D reduces to nonnegativity at the exceptional prime coefficients.",
      "status": "verified",
      "origin": "project",
      "details": "This reduction does not assign Cartier structures or intersection degrees to the positive and negative Weil parts of D.",
      "leanDeclarations": [
        "Negativity.negative_coefficient_coheight_one",
        "Negativity.negative_coefficient_exceptional",
        "Negativity.effective_iff_exceptional_coefficients_nonneg"
      ],
      "caveats": [],
      "dependencies": [
        "geom-normal-codim-one",
        "sem-ordinary-pushforward"
      ],
      "panels": [
        "C"
      ],
      "alternativeDependencies": [],
      "evidence": [
        {
          "label": "Exact declarations and their transitive axioms checked in Lean on 1 December 2026. Detailed source and verification records are retained locally.",
          "kind": "verification summary"
        }
      ]
    },
    {
      "id": "geom-principal-boundary",
      "title": "Clear denominators at a principal boundary",
      "statement": "On an affine target chart meeting the negative locus, a nonzero regular base section and positive integral scaling produce an adjusted divisor effective over the chart with coefficient zero at a still-negative prime of D.",
      "hypotheses": [
        "Y is normal integral Noetherian and X integral.",
        "The morphism is birational.",
        "A positive integer n is fixed and the affine chart meets a negative coefficient of D."
      ],
      "conclusion": "There exist g≠0, natural a,b with b>0, and y with D(y)<0, such that b n D + div(h^a) is locally effective and has coefficient zero at y; h is the genuine pullback of g.",
      "status": "verified",
      "origin": "project",
      "details": "A maximal ratio of finitely many negative coefficients to positive actual orders selects the boundary. A common denominator turns the rational adjustment into an honest Cartier multiple when a presentation of nD is supplied.",
      "leanDeclarations": [
        "Negativity.exists_denominator_cleared_principal_boundary",
        "Negativity.exists_affine_baseSection_denominator_cleared_boundary"
      ],
      "caveats": [],
      "dependencies": [
        "geom-birational-function-fields",
        "sem-divisor-presentations"
      ],
      "panels": [
        "A",
        "C"
      ],
      "alternativeDependencies": [],
      "evidence": [
        {
          "label": "Exact declarations and their transitive axioms checked in Lean on 1 December 2026. Detailed source and verification records are retained locally.",
          "kind": "verification summary"
        }
      ]
    },
    {
      "id": "geom-boundary-unit-locus",
      "title": "The boundary meets a genuine unit locus",
      "statement": "Cancellation of a negative coefficient forces a positive principal exponent and a nonunit base germ; the adjusted Cartier coefficient zero at the normal prime yields an open regular-unit neighborhood.",
      "hypotheses": [
        "Positive n and b, nonzero pulled function h, and a negative coefficient canceled to zero by b n D + div(h^a).",
        "For the open-unit conclusion, the adjusted divisor has an honest Cartier presentation and the ambient scheme is normal locally Noetherian."
      ],
      "conclusion": "The same center has a vanishing base germ and a source point outside the adjusted effective support.",
      "status": "verified",
      "origin": "project",
      "details": "These are proved consequences of the selected boundary, not extra hypotheses of the final target. The open unit locus lets a curve generic point avoid adjusted support without mapping to the generic point of a divisor.",
      "leanDeclarations": [
        "Negativity.principal_exponent_pos_of_negative_boundary",
        "Negativity.baseSection_germ_nonunit_of_negative_principal_boundary",
        "Negativity.CartierPresentation.exists_open_unit_locus_of_zero_coefficient"
      ],
      "caveats": [],
      "dependencies": [
        "geom-principal-boundary"
      ],
      "panels": [
        "C"
      ],
      "alternativeDependencies": [],
      "evidence": [
        {
          "label": "Exact declarations and their transitive axioms checked in Lean on 1 December 2026. Detailed source and verification records are retained locally.",
          "kind": "verification summary"
        }
      ]
    },
    {
      "id": "geom-horizontal-support",
      "title": "Horizontal support reaches the center fiber",
      "statement": "A nonzero affine base section that is nonunit at the center supplies a point of the adjusted effective Cartier support in that actual fiber.",
      "hypotheses": [
        "Proper birational morphism between normal integral schemes, with Noetherian source and locally Noetherian target.",
        "The original pushforward is effective.",
        "The principal adjustment has positive exponent and positive integral scaling, an honest Cartier presentation, and effectivity over the chart."
      ],
      "conclusion": "There exists z above the center with z in the adjusted Cartier support.",
      "status": "verified",
      "origin": "project",
      "details": "Choose a codimension-one base zero specializing to the center, lift its strict transform, obtain a positive adjusted coefficient there, and use properness and specialization-closed Cartier support to reach the center fiber. No assumption that the center is closed is used.",
      "leanDeclarations": [
        "Negativity.adjusted_support_meets_fiber_of_base_nonunit",
        "Negativity.CartierPresentation.effectiveSupport_meets_specialized_proper_fiber"
      ],
      "caveats": [],
      "dependencies": [
        "geom-normal-codim-one",
        "geom-boundary-unit-locus"
      ],
      "panels": [
        "C",
        "D"
      ],
      "alternativeDependencies": [],
      "evidence": [
        {
          "label": "Exact declarations and their transitive axioms checked in Lean on 1 December 2026. Detailed source and verification records are retained locally.",
          "kind": "verification summary"
        }
      ]
    },
    {
      "id": "geom-hartogs-sections",
      "title": "Regular functions descend to the normal base",
      "statement": "A proper birational morphism to a normal integral locally Noetherian target induces an isomorphism on regular sections over each nonempty affine target open.",
      "hypotheses": [
        "Y and X are integral.",
        "X is locally Noetherian with integrally closed stalks.",
        "The given morphism is proper and birational."
      ],
      "conclusion": "The actual section map Γ(U,O_X)→Γ(f⁻¹U,O_Y) is bijective.",
      "status": "verified",
      "origin": "project",
      "details": "The source sections embed into the common function field and are integral over the normal affine base ring. Normality forces every such section to descend. No connected-fiber premise is assumed.",
      "leanDeclarations": [
        "Negativity.birationalMorphism_affineSectionMap_bijective",
        "Negativity.birationalMorphism_affineSectionMap_isIso"
      ],
      "caveats": [],
      "dependencies": [
        "geom-birational-function-fields"
      ],
      "panels": [
        "C"
      ],
      "alternativeDependencies": [],
      "evidence": [
        {
          "label": "Exact declarations and their transitive axioms checked in Lean on 1 December 2026. Detailed source and verification records are retained locally.",
          "kind": "verification summary"
        }
      ]
    },
    {
      "id": "geom-relative-normalization",
      "title": "The relative normalization is the normal base",
      "statement": "For a proper birational morphism to a normal integral locally Noetherian target, the relative-normalization-to-target map is an isomorphism.",
      "hypotheses": [
        "Y and X are integral.",
        "X is locally Noetherian with integrally closed stalks.",
        "The morphism is proper and birational."
      ],
      "conclusion": "The map from the actual relative normalization back to X is an isomorphism.",
      "status": "verified",
      "origin": "project",
      "details": "The Zariski Main relative-normalization chart ring is the integral closure of the base sections in source sections. The preceding section isomorphism makes this chart map an isomorphism; affine-local checking globalizes it. Auxiliary surface/quasi-finite-locus lemmas are not extra assumptions of the final proof.",
      "leanDeclarations": [
        "Negativity.integralClosure_algebraMap_bijective_of_bijective",
        "Negativity.birational_fromNormalization_app_isIso",
        "Negativity.birational_fromNormalization_isIso"
      ],
      "caveats": [],
      "dependencies": [
        "geom-hartogs-sections"
      ],
      "panels": [
        "C"
      ],
      "alternativeDependencies": [],
      "evidence": [
        {
          "label": "Exact declarations and their transitive axioms checked in Lean on 1 December 2026. Detailed source and verification records are retained locally.",
          "kind": "verification summary"
        }
      ]
    },
    {
      "id": "geom-connected-fibers",
      "title": "Proper birational fibers are connected",
      "statement": "A proper birational morphism from an integral scheme to a normal integral locally Noetherian target has geometrically connected fibers.",
      "hypotheses": [
        "Y and X are integral.",
        "X is locally Noetherian and normal.",
        "The morphism is proper and birational."
      ],
      "conclusion": "Every actual residue-field fiber is preconnected, including fibers over nonclosed points.",
      "status": "verified",
      "origin": "mixed",
      "details": "The pinned Stein-factorization theorem gives geometric connectedness for the first relative-normalization factor. The normal-base isomorphism removes the second factor. This closes connectedness unconditionally in the target setting; the older formal-functions-surjectivity route is not used.",
      "leanDeclarations": [
        "Negativity.birational_geometricallyConnected_fibers",
        "Negativity.birational_preconnected_fibers",
        "Stacks.SteinFactorization.geometricallyConnected_toNormalization_of_isProper"
      ],
      "caveats": [],
      "dependencies": [
        "geom-relative-normalization"
      ],
      "panels": [
        "A",
        "D"
      ],
      "alternativeDependencies": [],
      "evidence": [
        {
          "label": "Exact declarations and their transitive axioms checked in Lean on 1 December 2026. Detailed source and verification records are retained locally.",
          "kind": "verification summary"
        }
      ]
    },
    {
      "id": "geom-fiber-crossing-component",
      "title": "Two closed points on opposite sides of support",
      "statement": "A nonempty proper closed subset of a proper preconnected residue-field fiber has a support point and a complementary point, both closed in the fiber and lying on one irreducible component.",
      "hypotheses": [
        "The morphism is proper and the fiber is preconnected.",
        "S is a nonempty proper closed subset of that actual fiber."
      ],
      "conclusion": "One irreducible closed component contains distinct closed points p∈S and q∉S.",
      "status": "verified",
      "origin": "project",
      "details": "Connected Noetherian topology first finds a component crossing S. The fiber is finite type over its residue field and therefore Jacobson; each side supplies a closed point. This is not a surface dimension argument.",
      "leanDeclarations": [
        "Negativity.exists_irreducibleComponent_crossing_closed_support",
        "Negativity.exists_closed_points_crossing_component",
        "Negativity.exists_closed_points_on_crossing_fiber_component"
      ],
      "caveats": [
        "The general selector has preconnectedness as a premise; the preceding theorem proves it for the actual proper birational fibers."
      ],
      "dependencies": [
        "geom-connected-fibers"
      ],
      "panels": [
        "D"
      ],
      "alternativeDependencies": [],
      "evidence": [
        {
          "label": "Exact declarations and their transitive axioms checked in Lean on 1 December 2026. Detailed source and verification records are retained locally.",
          "kind": "verification summary"
        }
      ]
    },
    {
      "id": "geom-two-point-curve",
      "title": "A curve through the two closed points",
      "statement": "Over an arbitrary field, two distinct closed points lying in one irreducible closed subset of a finite-type scheme lie on an irreducible closed subset of dimension one.",
      "hypotheses": [
        "A quasi-compact locally finite-type morphism to the spectrum of an arbitrary field.",
        "An irreducible closed subset contains distinct points p and q, closed in the ambient scheme."
      ],
      "conclusion": "There is an irreducible closed dimension-one subset of the ambient scheme containing both points.",
      "status": "verified",
      "origin": "axiom_stacks",
      "details": "Applied to the actual fiber over its own residue field, this supplies the one-dimensional support used by the reduced-curve construction. It uses neither an extension of the field nor a Bertini/smoothness hypothesis.",
      "leanDeclarations": [
        "Stacks.Algebraization.CurveThroughPoints.exists_dim_one_of_mem"
      ],
      "caveats": [
        "The exported conclusion supplies a curve in the ambient scheme containing both points; it need not assert containment in the originally supplied irreducible component."
      ],
      "dependencies": [
        "geom-fiber-crossing-component"
      ],
      "panels": [
        "D"
      ],
      "alternativeDependencies": [],
      "evidence": [
        {
          "label": "Exact declarations and their transitive axioms checked in Lean on 1 December 2026. Detailed source and verification records are retained locally.",
          "kind": "verification summary"
        },
        {
          "label": "Pinned AxiomMath/Stacks formal library",
          "url": "https://github.com/AxiomMath/Stacks/tree/5ed82d14634e8d9576bb844c7bd4e3da66d450e7",
          "kind": "upstream source"
        }
      ]
    },
    {
      "id": "geom-contracted-support-curve",
      "title": "An actual contracted curve crosses Cartier support",
      "statement": "An irreducible closed one-dimensional subset of a proper fiber crossing the adjusted Cartier support gives a proper integral contracted curve whose generic image avoids that support and whose codimension-one point meets it.",
      "hypotheses": [
        "The ambient source is normal integral locally Noetherian and the morphism is proper.",
        "The honest Cartier presentation is effective over the relevant chart preimage.",
        "The selected curve subset contains a point in support and a point outside support."
      ],
      "conclusion": "A genuine member of ContractedCurve f over the actual residue field, with generic support avoidance and a codimension-one support contact.",
      "status": "verified",
      "origin": "project",
      "details": "Take the reduced induced closed subscheme, prove integrality and dimension one from its topology, and inherit properness from the fiber. The point outside closed support excludes the generic point from support; the contact point is nongeneric and hence codimension one on the curve.",
      "leanDeclarations": [
        "Negativity.reducedInducedCurve_isIntegral_and_dimension_one",
        "Negativity.reducedInducedCurve_asContractedCurve",
        "Negativity.reducedInducedCurve_crosses_closed_support",
        "Negativity.CartierPresentation.crossing_of_one_dimensional_fiber_subset",
        "Negativity.CartierPresentation.exists_contractedCurve_crossing_effectiveSupport"
      ],
      "caveats": [],
      "dependencies": [
        "geom-two-point-curve",
        "geom-connected-fibers"
      ],
      "panels": [
        "A",
        "D"
      ],
      "alternativeDependencies": [],
      "evidence": [
        {
          "label": "Exact declarations and their transitive axioms checked in Lean on 1 December 2026. Detailed source and verification records are retained locally.",
          "kind": "verification summary"
        }
      ]
    },
    {
      "id": "geom-support-crossing",
      "title": "The geometric crossing obligation is proved",
      "statement": "Every denominator-cleared affine principal boundary arising under the target birational normal hypotheses has an actual contracted curve generically avoiding adjusted support and meeting it in codimension one.",
      "hypotheses": [
        "Normal varieties over an arbitrary field and a proper birational morphism.",
        "The original rational Weil divisor has effective pushforward.",
        "A positive Cartier multiple has an honest presentation."
      ],
      "conclusion": "HasAffinePrincipalBoundarySupportCrossing holds; it is a proved intermediate proposition rather than an assumption of the final theorem.",
      "status": "verified",
      "origin": "project",
      "details": "The zero boundary coefficient supplies a point outside support, horizontal incidence supplies a support point in the same fiber, and connectedness plus two-point curve selection supplies the crossing curve. The statement has no surface, closed-center, field-extension or nef hypothesis.",
      "leanDeclarations": [
        "Negativity.hasAffinePrincipalBoundarySupportCrossing_of_birational_normal"
      ],
      "caveats": [
        "Individual curve-selection lemmas have connectedness/support premises; all are discharged here from the target setting."
      ],
      "dependencies": [
        "geom-horizontal-support",
        "geom-boundary-unit-locus",
        "geom-contracted-support-curve"
      ],
      "panels": [
        "A",
        "C",
        "D"
      ],
      "alternativeDependencies": [],
      "evidence": [
        {
          "label": "Exact declarations and their transitive axioms checked in Lean on 1 December 2026. Detailed source and verification records are retained locally.",
          "kind": "verification summary"
        }
      ]
    },
    {
      "id": "geom-principal-twist-degree",
      "title": "Principal adjustment preserves the sheaf degree",
      "statement": "Multiplying every Cartier equation by the same nonzero rational function preserves its transition cocycle and the actual normalized associated-sheaf degree on every proper integral curve.",
      "hypotheses": [
        "An honest Cartier presentation on an integral Noetherian ambient scheme.",
        "A nonzero ambient rational function.",
        "A map from a proper integral dimension-one curve over an arbitrary field."
      ],
      "conclusion": "The adjusted Cartier degree equals the original Cartier degree, even for curves contained in the original divisor support.",
      "status": "verified",
      "origin": "project",
      "details": "The proof pulls the unchanged transition ratios, rather than restricting an ambient rational equation that may vanish identically on the curve. It therefore works on singular and nondominant curve maps.",
      "leanDeclarations": [
        "Negativity.CartierPresentation.addPrincipal",
        "Negativity.CartierPresentation.addPrincipal_transitionPullback",
        "Negativity.CartierPresentation.addPrincipal_associatedNormalizedDegree"
      ],
      "caveats": [],
      "dependencies": [
        "sem-associated-qdegree"
      ],
      "panels": [
        "C"
      ],
      "alternativeDependencies": [],
      "evidence": [
        {
          "label": "Exact declarations and their transitive axioms checked in Lean on 1 December 2026. Detailed source and verification records are retained locally.",
          "kind": "verification summary"
        }
      ]
    },
    {
      "id": "geom-positive-crossing-degree",
      "title": "A support crossing forces positive degree",
      "statement": "If a positive scaled principal adjustment is effective near a proper integral curve, generically avoids its support and has a nonunit contact in codimension one, then the original Q-Cartier divisor has strictly positive degree on that curve.",
      "hypotheses": [
        "Normal integral Noetherian ambient scheme; Q-Cartier D and an honest presentation of nD with n>0.",
        "Positive scaling b, nonzero h, and local effectivity of b n D + div(h^a) near the curve image.",
        "An actual support crossing on a proper integral curve generically avoiding the adjusted support."
      ],
      "conclusion": "The intrinsic Q-Cartier associated degree of D on the curve is strictly positive.",
      "status": "verified",
      "origin": "project",
      "details": "A nonunit local equation makes the effective pulled Cartier divisor nonzero. Strict positivity, principal-twist invariance, positive scaling and division by n transfer the sign to D. No degree is assigned to its separate positive/negative Weil parts.",
      "leanDeclarations": [
        "Negativity.CartierPresentation.associatedNormalizedDegree_pos_of_local_principal_boundary",
        "Negativity.qCartierDegree_pos_of_cleared_principal_open_crossing"
      ],
      "caveats": [],
      "dependencies": [
        "geom-principal-twist-degree",
        "geom-principal-boundary",
        "sem-associated-qdegree"
      ],
      "panels": [
        "A",
        "C"
      ],
      "alternativeDependencies": [],
      "evidence": [
        {
          "label": "Exact declarations and their transitive axioms checked in Lean on 1 December 2026. Detailed source and verification records are retained locally.",
          "kind": "verification summary"
        }
      ]
    },
    {
      "id": "geom-nef-contradiction",
      "title": "Positive crossing degree contradicts relative nefness",
      "statement": "Under the target hypotheses, an affine principal-boundary crossing criterion implies that D is effective.",
      "hypotheses": [
        "Projective birational morphism between normal varieties over an arbitrary field.",
        "D is Q-Cartier, −D is relatively nef, and the pushforward is effective.",
        "For this intermediate theorem only: the geometric support-crossing criterion is supplied."
      ],
      "conclusion": "Any alleged negative coefficient produces a contracted curve with deg(D)>0, whereas relative nefness of −D gives deg(D)≤0.",
      "status": "verified",
      "origin": "project",
      "details": "The boundary is constructed on an affine chart containing a negative coefficient. Support contact produces the actual nonunit local-equation contact, so the strict-degree lemma applies. The geometric premise is discharged by the preceding crossing theorem when proving the final result.",
      "leanDeclarations": [
        "Negativity.affinePrincipalBoundarySupportCrossing_implies_crossing",
        "Negativity.effective_of_affine_principal_boundary_crossing",
        "Negativity.effective_of_affine_principal_boundary_support_crossing"
      ],
      "caveats": [
        "This card displays the conditional assembly lemma; the final theorem has no crossing or connectedness assumption."
      ],
      "dependencies": [
        "geom-negative-exceptional",
        "geom-principal-boundary",
        "geom-positive-crossing-degree",
        "sem-proper-curve-nef"
      ],
      "panels": [
        "A",
        "C"
      ],
      "alternativeDependencies": [],
      "evidence": [
        {
          "label": "Exact declarations and their transitive axioms checked in Lean on 1 December 2026. Detailed source and verification records are retained locally.",
          "kind": "verification summary"
        }
      ],
      "milestoneKinds": [
        "conditional"
      ]
    },
    {
      "id": "geom-negativity-final",
      "title": "The approved Negativity Lemma is proved",
      "statement": "For a projective birational morphism f:Y→X of normal varieties over an arbitrary field and a Q-Cartier rational Weil divisor D on Y, if −D is f-nef and f_*D is effective, then D is effective.",
      "hypotheses": [
        "An arbitrary field k and arbitrary Lean universe.",
        "Y and X are normal varieties over k and f is a morphism over k.",
        "f is projective and birational.",
        "D is a Q-Cartier rational Weil divisor; −D is f-nef; f_*D is coefficientwise effective."
      ],
      "conclusion": "Every coefficient of D is nonnegative.",
      "status": "verified",
      "origin": "project",
      "details": "The exact human-approved proposition is unchanged. Choose a positive Cartier multiple, apply the proved all-dimensional geometric crossing obligation, and conclude by the nef contradiction. Conventional Stacks-projective and Euler-nef corollaries are also proved in the current semantic chain.",
      "leanDeclarations": [
        "Negativity.NegativityLemmaStatement",
        "Negativity.negativityLemmaStatement_proved"
      ],
      "caveats": [
        "This is the approved projective reverse-effectivity implication, not every assertion of the full proper Kollár–Mori lemma.",
        "No algebraic closure, perfection, characteristic-zero, smoothness, surface or closed-center hypothesis is added.",
        "The ordinary Linux-sandbox comparator is unavailable on macOS; recorded Lean verification and axiom audits passed."
      ],
      "dependencies": [
        "geom-support-crossing",
        "geom-nef-contradiction"
      ],
      "panels": [
        "A",
        "C"
      ],
      "alternativeDependencies": [],
      "evidence": [
        {
          "label": "Exact declarations and their transitive axioms checked in Lean on 1 December 2026. Detailed source and verification records are retained locally.",
          "kind": "verification summary"
        }
      ]
    },
    {
      "id": "sem-divisor-presentations",
      "title": "Genuine Q-Cartier divisor data",
      "statement": "A rational Weil divisor is a codimension-one rational cycle; it is Q-Cartier when a positive integer multiple has nonzero local equations with genuine regular-unit ratios on overlaps.",
      "hypotheses": [
        "An arbitrary field k and arbitrary Lean universe u; no algebraic closure, perfection or characteristic restriction.",
        "The ambient scheme is integral and locally Noetherian."
      ],
      "conclusion": "A rational Weil divisor is a codimension-one rational cycle; it is Q-Cartier when a positive integer multiple has nonzero local equations with genuine regular-unit ratios on overlaps.",
      "status": "verified",
      "origin": "mixed",
      "details": "Verified definitions: effectivity means coefficientwise nonnegativity. Honest Cartier presentations encode regular-unit gluing, rather than replacing it by a diagnostic equality of codimension-one orders. The same data supports the actual associated invertible sheaf. This card records the checked definitions, not a separate effectivity theorem.",
      "leanDeclarations": [
        "Negativity.QWeilDivisor",
        "Negativity.CartierPresentation",
        "Negativity.IsQCartier"
      ],
      "caveats": [
        "The weaker order-only diagnostic predicate is not the Q-Cartier hypothesis of the final theorem."
      ],
      "dependencies": [],
      "panels": [
        "B"
      ],
      "alternativeDependencies": [],
      "evidence": [
        {
          "label": "Exact declarations and their transitive axioms checked in Lean on 1 December 2026. Detailed source and verification records are retained locally.",
          "kind": "verification summary"
        }
      ],
      "milestoneKinds": [
        "definitions"
      ]
    },
    {
      "id": "sem-normalization-principal",
      "title": "Finite normalization and principal degree zero",
      "statement": "Every proper integral curve over an arbitrary field has finite intrinsic normalization, and every principal divisor on the original possibly singular curve has residue-weighted degree zero.",
      "hypotheses": [
        "An arbitrary field k and arbitrary Lean universe u; no algebraic closure, perfection or characteristic restriction.",
        "The curve is integral, proper over k and has Krull dimension one."
      ],
      "conclusion": "Every proper integral curve over an arbitrary field has finite intrinsic normalization, and every principal divisor on the original possibly singular curve has residue-weighted degree zero.",
      "status": "verified",
      "origin": "project",
      "details": "Finite normalization includes inseparable cases. The principal-degree theorem is on the original singular curve, so the degree construction is not restricted to smooth or normal test curves.",
      "leanDeclarations": [
        "Negativity.normalizeMap_isFinite_of_proper_curve",
        "Negativity.principalCurveDegree_proper_integral_curve"
      ],
      "caveats": [
        "The intermediate normal-curve product formula alone would not cover every contracted test curve."
      ],
      "dependencies": [
        "sem-divisor-presentations"
      ],
      "panels": [
        "B"
      ],
      "alternativeDependencies": [],
      "evidence": [
        {
          "label": "Exact declarations and their transitive axioms checked in Lean on 1 December 2026. Detailed source and verification records are retained locally.",
          "kind": "verification summary"
        }
      ]
    },
    {
      "id": "sem-associated-qdegree",
      "title": "Actual pulled sheaf and choice-independent Q-degree",
      "statement": "The normalized degree agrees with the signed rational-section divisor degree of the actual pulled associated sheaf; dividing by a positive Cartier index is independent of the chosen presentation and index on a normal ambient scheme.",
      "hypotheses": [
        "An arbitrary field k and arbitrary Lean universe u; no algebraic closure, perfection or characteristic restriction.",
        "A proper integral one-dimensional curve maps to an integral locally Noetherian ambient scheme.",
        "Normal ambient stalks are required for the stated Q-index/presentation comparison."
      ],
      "conclusion": "The normalized degree agrees with the signed rational-section divisor degree of the actual pulled associated sheaf; dividing by a positive Cartier index is independent of the chosen presentation and index on a normal ambient scheme.",
      "status": "verified",
      "origin": "project",
      "details": "The construction pulls the generator-change cocycle of O(nD) to the intrinsic normalization. It does not restrict an ambient rational equation that might vanish identically on the curve. The signed comparison returns to the original singular curve and uses the genuine associated sheaf.",
      "leanDeclarations": [
        "Negativity.CartierPresentation.associatedNormalizedDegree_eq_signedCurveDegree",
        "Negativity.qCartierAssociatedNormalizedDegree_eq_signedCartierRatio",
        "Negativity.CartierPresentation.associatedModuleSheaf_stacksIsInvertible"
      ],
      "caveats": [
        "Curves contained in the ambient divisor support are included; normality of those curves is not assumed."
      ],
      "dependencies": [
        "sem-divisor-presentations",
        "sem-normalization-principal"
      ],
      "panels": [
        "B"
      ],
      "alternativeDependencies": [],
      "evidence": [
        {
          "label": "Exact declarations and their transitive axioms checked in Lean on 1 December 2026. Detailed source and verification records are retained locally.",
          "kind": "verification summary"
        }
      ]
    },
    {
      "id": "sem-effective-curve-degree",
      "title": "Effective Q-divisor degree on a curve",
      "statement": "On a proper integral curve, the intrinsic Q-Cartier degree of a divisor on that curve equals its residue-weighted Weil degree and is nonnegative when the divisor is effective.",
      "hypotheses": [
        "An arbitrary field k and arbitrary Lean universe u; no algebraic closure, perfection or characteristic restriction.",
        "The curve is integral, locally Noetherian, proper over k and one-dimensional.",
        "The Q-Weil divisor on that curve is Q-Cartier; nonnegativity additionally assumes effectivity."
      ],
      "conclusion": "On a proper integral curve, the intrinsic Q-Cartier degree of a divisor on that curve equals its residue-weighted Weil degree and is nonnegative when the divisor is effective.",
      "status": "verified",
      "origin": "project",
      "details": "This verifies the expected sign convention for genuine effective divisors on singular curves. It should not be misread as asserting that every effective ambient divisor has nonnegative restriction to every curve contained in its support.",
      "leanDeclarations": [
        "Negativity.qCartierAssociatedNormalizedDegree_id_eq_weilDegree",
        "Negativity.qCartierAssociatedNormalizedDegree_id_nonneg_of_effective"
      ],
      "caveats": [],
      "dependencies": [
        "sem-associated-qdegree"
      ],
      "panels": [
        "B"
      ],
      "alternativeDependencies": [],
      "evidence": [
        {
          "label": "Exact declarations and their transitive axioms checked in Lean on 1 December 2026. Detailed source and verification records are retained locally.",
          "kind": "verification summary"
        }
      ]
    },
    {
      "id": "sem-finite-degree-sign",
      "title": "Finite curve covers preserve the degree sign",
      "statement": "A finite dominant morphism between proper integral curves preserves and reflects nonnegativity of the pulled Q-Cartier degree.",
      "hypotheses": [
        "An arbitrary field k and arbitrary Lean universe u; no algebraic closure, perfection or characteristic restriction.",
        "Both integral curves have Krull dimension one; the target curve is proper over k.",
        "The finite map sends the source generic point to the target generic point; a positive Cartier index and honest presentation are supplied."
      ],
      "conclusion": "A finite dominant morphism between proper integral curves preserves and reflects nonnegativity of the pulled Q-Cartier degree.",
      "status": "verified",
      "origin": "project",
      "details": "The scalar comparison is obtained through the actual dominant normalization lift, whose generic function-field degree is strictly positive. This supports passage from arbitrary curve maps to their closed image curves, including singular images.",
      "leanDeclarations": [
        "Negativity.CartierPresentation.associatedNormalizedDegree_qIndex_nonneg_iff_singularTarget"
      ],
      "caveats": [],
      "dependencies": [
        "sem-associated-qdegree",
        "sem-normalization-principal"
      ],
      "panels": [
        "B"
      ],
      "alternativeDependencies": [],
      "evidence": [
        {
          "label": "Exact declarations and their transitive axioms checked in Lean on 1 December 2026. Detailed source and verification records are retained locally.",
          "kind": "verification summary"
        }
      ]
    },
    {
      "id": "sem-proper-curve-nef",
      "title": "Nefness tests all genuine contracted proper curves",
      "statement": "Relative nefness of a Q-Cartier divisor means nonnegative normalized Q-degree on every integral proper one-dimensional curve mapping into a residue-field fiber.",
      "hypotheses": [
        "The ambient source is integral and locally Noetherian.",
        "Each base point x is allowed, including nonclosed points; the test curve is proper over its actual residue field κ(x)."
      ],
      "conclusion": "Relative nefness of a Q-Cartier divisor means nonnegative normalized Q-degree on every integral proper one-dimensional curve mapping into a residue-field fiber.",
      "status": "verified",
      "origin": "project",
      "details": "Verified definitions and sign theorem: ContractedCurve includes the actual map to the source, its proper structure map over κ(x), and the over-fiber equality. IsNefOver includes Q-Cartierness and quantifies over every positive Cartier multiple and every honest presentation. Its negation-sign theorem turns nefness of −D into nonpositive D-degree.",
      "leanDeclarations": [
        "Negativity.ContractedCurve",
        "Negativity.IsNefOver",
        "Negativity.isNefOver_neg_iff"
      ],
      "caveats": [
        "A test curve need not be embedded or normal. It is not restricted to fibers over closed base points."
      ],
      "dependencies": [
        "sem-associated-qdegree"
      ],
      "panels": [
        "A",
        "B"
      ],
      "alternativeDependencies": [],
      "evidence": [
        {
          "label": "Exact declarations and their transitive axioms checked in Lean on 1 December 2026. Detailed source and verification records are retained locally.",
          "kind": "verification summary"
        }
      ],
      "milestoneKinds": [
        "definitions"
      ]
    },
    {
      "id": "sem-closed-fiber-tests",
      "title": "Closed image curves suffice for nefness",
      "statement": "For separated locally finite-type morphisms, testing all contracted proper integral curves is equivalent to testing those closed immersed in the actual residue-field fiber.",
      "hypotheses": [
        "The source is integral and locally Noetherian.",
        "The morphism is separated and locally of finite type; the project projectivity class supplies these hypotheses."
      ],
      "conclusion": "For separated locally finite-type morphisms, testing all contracted proper integral curves is equivalent to testing those closed immersed in the actual residue-field fiber.",
      "status": "verified",
      "origin": "project",
      "details": "A nonconstant test map factors through its actual proper integral one-dimensional scheme-theoretic image in the fiber. Its finite dominant map preserves degree sign; constant maps have degree zero. Thus embedded curve tests lose no nefness information.",
      "leanDeclarations": [
        "Negativity.isNefOver_iff_closedFiberCurves",
        "Negativity.isNefOver_iff_closedFiberCurves_of_projective"
      ],
      "caveats": [
        "Closed refers to the curve immersion in the fiber, not to a requirement that the base point be closed."
      ],
      "dependencies": [
        "sem-proper-curve-nef",
        "sem-finite-degree-sign"
      ],
      "panels": [
        "E"
      ],
      "alternativeDependencies": [],
      "evidence": [
        {
          "label": "Exact declarations and their transitive axioms checked in Lean on 1 December 2026. Detailed source and verification records are retained locally.",
          "kind": "verification summary"
        }
      ]
    },
    {
      "id": "sem-ordinary-pushforward",
      "title": "Cycle pushforward has ordinary birational meaning",
      "statement": "For a proper birational morphism onto a normal integral locally Noetherian target, codimension-one pushforward coefficients agree with ordinary Weil pushforward, and exceptional prime divisors contribute zero.",
      "hypotheses": [
        "The source and target are integral; the target has integrally closed stalks.",
        "Properness and an actual dense-open birational isomorphism are assumed for coefficient preservation."
      ],
      "conclusion": "For a proper birational morphism onto a normal integral locally Noetherian target, codimension-one pushforward coefficients agree with ordinary Weil pushforward, and exceptional prime divisors contribute zero.",
      "status": "verified",
      "origin": "project",
      "details": "The pushforward is the actual algebraic-cycle map with coheight weights. Isomorphism neighborhoods at codimension-one target points identify the unique coefficient and residue-field degree; primes whose images do not have codimension one are killed. Thus effectivity of the pushed cycle has the intended birational divisor meaning.",
      "leanDeclarations": [
        "Negativity.pushforwardCycle_apply_codimOne_birational",
        "Negativity.pushforwardCycle_exceptional_prime_eq_zero"
      ],
      "caveats": [],
      "dependencies": [
        "sem-divisor-presentations",
        "geom-normal-codim-one"
      ],
      "panels": [
        "E"
      ],
      "alternativeDependencies": [],
      "evidence": [
        {
          "label": "Exact declarations and their transitive axioms checked in Lean on 1 December 2026. Detailed source and verification records are retained locally.",
          "kind": "verification summary"
        }
      ]
    },
    {
      "id": "sem-conventional-projectivity",
      "title": "Conventional projectivity supplies the project interface",
      "statement": "A morphism projective in the conventional projective-bundle sense, with normal variety source, satisfies the project proper-plus-relatively-ample-Cartier interface.",
      "hypotheses": [
        "An arbitrary field k and arbitrary Lean universe u; no algebraic closure, perfection or characteristic restriction.",
        "Normal varieties are integral, separated and finite type over k, with integrally closed stalks.",
        "The given source-to-target morphism satisfies AlgebraicGeometry.IsProjective."
      ],
      "conclusion": "A morphism projective in the conventional projective-bundle sense, with normal variety source, satisfies the project proper-plus-relatively-ample-Cartier interface.",
      "status": "verified",
      "origin": "project",
      "details": "The proof obtains an actual relatively ample invertible sheaf, a regular meromorphic section and genuine Cartier data, then verifies the associated affine-section criterion. This is the direction needed to apply the approved theorem to a conventional projective morphism.",
      "leanDeclarations": [
        "Negativity.stacksProjective_isProjectiveMorphism"
      ],
      "caveats": [
        "The reverse formal comparison to conventional projective-bundle projectivity is a separate open extension."
      ],
      "dependencies": [
        "sem-divisor-presentations"
      ],
      "panels": [
        "A",
        "E"
      ],
      "alternativeDependencies": [],
      "evidence": [
        {
          "label": "Exact declarations and their transitive axioms checked in Lean on 1 December 2026. Detailed source and verification records are retained locally.",
          "kind": "verification summary"
        }
      ]
    },
    {
      "id": "sem-effective-euler-degree",
      "title": "Effective Cartier Euler degree is actual Weil degree",
      "statement": "On a possibly singular proper integral curve, the Euler-characteristic degree of O(E) equals the residue-weighted degree of the genuine canonical meromorphic divisor of any effective Cartier divisor E.",
      "hypotheses": [
        "An arbitrary field k and arbitrary Lean universe u; no algebraic closure, perfection or characteristic restriction.",
        "The curve is integral, locally Noetherian, proper over k and one-dimensional.",
        "E is an actual effective Cartier ideal-sheaf datum."
      ],
      "conclusion": "On a possibly singular proper integral curve, the Euler-characteristic degree of O(E) equals the residue-weighted degree of the genuine canonical meromorphic divisor of any effective Cartier divisor E.",
      "status": "verified",
      "origin": "project",
      "details": "The proof identifies local meromorphic orders with actual zero-scheme quotient lengths, proves the zero scheme finite, and sums those lengths with the actual residue-field degrees. This includes singular and support points.",
      "leanDeclarations": [
        "Negativity.effectiveCartier_eulerDegree_eq_canonicalMeromorphicWeilDegree"
      ],
      "caveats": [],
      "dependencies": [
        "sem-divisor-presentations"
      ],
      "panels": [
        "E"
      ],
      "alternativeDependencies": [],
      "evidence": [
        {
          "label": "Exact declarations and their transitive axioms checked in Lean on 1 December 2026. Detailed source and verification records are retained locally.",
          "kind": "verification summary"
        }
      ]
    },
    {
      "id": "sem-signed-euler-degree",
      "title": "Signed Euler degree under a genuine tensor decomposition",
      "statement": "If an invertible sheaf L on a proper integral curve has an actual isomorphism L⊗O(E′)≅O(E) for effective Cartier divisors, its Euler degree equals the weighted Weil degree of any regular meromorphic section.",
      "hypotheses": [
        "An arbitrary field k and arbitrary Lean universe u; no algebraic closure, perfection or characteristic restriction.",
        "The curve is integral, locally Noetherian, proper over k and one-dimensional.",
        "L is invertible; E and E′ are effective Cartier divisors; the displayed tensor isomorphism is supplied."
      ],
      "conclusion": "If an invertible sheaf L on a proper integral curve has an actual isomorphism L⊗O(E′)≅O(E) for effective Cartier divisors, its Euler degree equals the weighted Weil degree of any regular meromorphic section.",
      "status": "verified",
      "origin": "project",
      "details": "The effective-factor identities combine with the signed tensor-divisor formula and a principal correction of degree zero. Arbitrary meromorphic frames are allowed. Existence of the effective tensor decomposition is a genuine hypothesis of this intermediate theorem and is constructed in the projective application.",
      "leanDeclarations": [
        "Negativity.invertibleCurveDegree_eq_meromorphicQWeilDegree_of_effectiveTensor"
      ],
      "caveats": [
        "No degree oracle or arbitrary unstated effective decomposition is assumed."
      ],
      "dependencies": [
        "sem-effective-euler-degree",
        "sem-normalization-principal"
      ],
      "panels": [
        "E"
      ],
      "alternativeDependencies": [],
      "evidence": [
        {
          "label": "Exact declarations and their transitive axioms checked in Lean on 1 December 2026. Detailed source and verification records are retained locally.",
          "kind": "verification summary"
        }
      ],
      "milestoneKinds": [
        "conditional"
      ]
    },
    {
      "id": "sem-closed-fiber-euler",
      "title": "Projectivity closes the actual pulled-sheaf Euler bridge",
      "statement": "For a conventional projective morphism from a normal variety, the normalized degree on each embedded contracted integral fiber curve equals the Euler degree of the genuinely pulled associated invertible sheaf.",
      "hypotheses": [
        "An arbitrary field k and arbitrary Lean universe u; no algebraic closure, perfection or characteristic restriction.",
        "Normal varieties are integral, separated and finite type over k, with integrally closed stalks.",
        "The morphism is conventionally projective.",
        "The actual curve is closed immersed in a residue-field fiber at any base point; an honest Cartier presentation is supplied."
      ],
      "conclusion": "For a conventional projective morphism from a normal variety, the normalized degree on each embedded contracted integral fiber curve equals the Euler degree of the genuinely pulled associated invertible sheaf.",
      "status": "verified",
      "origin": "project",
      "details": "Projectivity supplies an ample witness and constructs the effective-Cartier tensor decomposition for the actual pulled sheaf. The signed identity then proves the degree equality, even for singular curves or curves lying in ambient divisor support. The proof uses the effective-Cartier tensor comparison on the actual pulled sheaf.",
      "leanDeclarations": [
        "Negativity.CartierPresentation.exists_effectiveCartier_tensor_difference_closedFiber",
        "Negativity.CartierPresentation.associatedNormalizedDegree_eq_closedFiberEuler"
      ],
      "caveats": [
        "An unrestricted Euler comparison on every arbitrary proper curve without the projectivity-supplied witness is not asserted."
      ],
      "dependencies": [
        "sem-associated-qdegree",
        "sem-signed-euler-degree",
        "sem-conventional-projectivity"
      ],
      "panels": [
        "E"
      ],
      "alternativeDependencies": [],
      "evidence": [
        {
          "label": "Exact declarations and their transitive axioms checked in Lean on 1 December 2026. Detailed source and verification records are retained locally.",
          "kind": "verification summary"
        }
      ]
    },
    {
      "id": "sem-euler-nef-equivalence",
      "title": "Conventional Euler-nefness equals the approved nef predicate",
      "statement": "For a conventional projective morphism from a normal variety, IsNefOver is equivalent to nonnegative Euler degree of the actual pulled associated sheaf on every embedded integral residue-field fiber curve, divided by each positive Cartier index.",
      "hypotheses": [
        "An arbitrary field k and arbitrary Lean universe u; no algebraic closure, perfection or characteristic restriction.",
        "Normal varieties are integral, separated and finite type over k, with integrally closed stalks.",
        "The morphism is conventionally projective, separated and locally of finite type."
      ],
      "conclusion": "For a conventional projective morphism from a normal variety, IsNefOver is equivalent to nonnegative Euler degree of the actual pulled associated sheaf on every embedded integral residue-field fiber curve, divided by each positive Cartier index.",
      "status": "verified",
      "origin": "project",
      "details": "The Euler test independently uses the actual invertible sheaf pulled to the original curve, not an assumed divisor-degree surrogate. It includes Q-Cartierness and all positive presentations. The embedded-curve reduction then recovers all proper contracted curve maps.",
      "leanDeclarations": [
        "Negativity.isNefOver_iff_closedFiberEuler_of_projective"
      ],
      "caveats": [
        "Curves lie over arbitrary residue-field points; their embedding is closed in the fiber."
      ],
      "dependencies": [
        "sem-closed-fiber-euler",
        "sem-closed-fiber-tests"
      ],
      "panels": [
        "A",
        "E"
      ],
      "alternativeDependencies": [],
      "evidence": [
        {
          "label": "Exact declarations and their transitive axioms checked in Lean on 1 December 2026. Detailed source and verification records are retained locally.",
          "kind": "verification summary"
        }
      ]
    },
    {
      "id": "sem-conventional-negativity",
      "title": "The conventional projective Euler-nef Negativity Lemma",
      "statement": "For a projective birational morphism of normal varieties over an arbitrary field, a Q-Cartier rational divisor D is effective if −D is relatively nef in the conventional Euler-degree sense and f_*D is effective.",
      "hypotheses": [
        "An arbitrary field k and arbitrary Lean universe u; no algebraic closure, perfection or characteristic restriction.",
        "Normal varieties are integral, separated and finite type over k, with integrally closed stalks.",
        "The given f is over k, conventionally projective and birational.",
        "D is a rational Q-Cartier Weil divisor; −D satisfies the closed fiber Euler-nef test; the genuine birational pushforward is effective."
      ],
      "conclusion": "For a projective birational morphism of normal varieties over an arbitrary field, a Q-Cartier rational divisor D is effective if −D is relatively nef in the conventional Euler-degree sense and f_*D is effective.",
      "status": "verified",
      "origin": "project",
      "details": "This is a proved corollary of the unchanged approved projective reverse-effectivity theorem. The conventional projectivity bridge, pushforward comparison and Euler-nef equivalence preserve all normality, birationality, Q-Cartierness, over-base and pushforward assumptions. The earlier conventional projectivity corollary is also proved using the original IsNefOver interface.",
      "leanDeclarations": [
        "Negativity.negativityLemma_of_stacksProjective",
        "Negativity.negativityLemma_of_stacksProjective_eulerNef"
      ],
      "caveats": [
        "No algebraic closure, characteristic-zero, smoothness, surface-dimension or connected-fiber assumption is added.",
        "This is the approved projective Q-Cartier reverse-effectivity implication, not every assertion of the full Kollár–Mori lemma."
      ],
      "dependencies": [
        "sem-euler-nef-equivalence",
        "sem-ordinary-pushforward",
        "sem-conventional-projectivity",
        "geom-negativity-final"
      ],
      "panels": [
        "A",
        "E"
      ],
      "alternativeDependencies": [],
      "evidence": [
        {
          "label": "Exact declarations and their transitive axioms checked in Lean on 1 December 2026. Detailed source and verification records are retained locally.",
          "kind": "verification summary"
        }
      ]
    },
    {
      "id": "ext-reverse-projectivity",
      "title": "Compare the projectivity definitions in both directions",
      "statement": "Establish the reverse formal comparison from the project's affine-section projectivity predicate to conventional relative projective-bundle projectivity.",
      "hypotheses": [
        "A morphism satisfying the project's projectivity predicate, under the appropriate scheme hypotheses."
      ],
      "conclusion": "A formal comparison with the conventional projective-bundle definition in the reverse direction.",
      "status": "planned",
      "origin": "unassigned",
      "details": "Conventional projectivity already implies the project predicate and is sufficient for the proved conventional Negativity Lemma. The reverse comparison is an optional strengthening of the interface.",
      "leanDeclarations": [],
      "caveats": [
        "This is not a missing premise of either proved effectivity theorem."
      ],
      "dependencies": [],
      "panels": [
        "F"
      ],
      "alternativeDependencies": [],
      "evidence": [],
      "milestoneKinds": [
        "optional"
      ]
    },
    {
      "id": "ext-unrestricted-euler",
      "title": "An unrestricted proper-curve Euler comparison",
      "statement": "Identify the normalized order degree with Euler degree for all relevant proper integral curve pullbacks without a separately supplied ample-sheaf witness.",
      "hypotheses": [
        "Proper integral curves over arbitrary fields; genuine associated invertible-sheaf pullbacks and positive Cartier indices."
      ],
      "conclusion": "An Euler-degree comparison beyond the projectivity-supplied witness setting used by the completed conventional corollary.",
      "status": "planned",
      "origin": "unassigned",
      "details": "The completed proof obtains an effective-Cartier tensor decomposition on closed curves in projective fibers. The broader comparison without that supplied witness is not claimed in the current project records.",
      "leanDeclarations": [],
      "caveats": [
        "The projective closed-fiber comparison and conventional Euler-nef corollary are already proved."
      ],
      "dependencies": [],
      "panels": [
        "F"
      ],
      "alternativeDependencies": [],
      "evidence": [],
      "milestoneKinds": [
        "optional"
      ]
    },
    {
      "id": "ext-proper-nonprojective",
      "title": "A proper, nonprojective Negativity Lemma",
      "statement": "Extend the approved reverse-effectivity implication to proper birational morphisms of normal varieties without assuming projectivity.",
      "hypotheses": [
        "A proper birational morphism of normal varieties; D is a Q-Cartier Q-divisor; −D is relatively nef and f_*D is effective."
      ],
      "conclusion": "D is effective, without a projectivity hypothesis.",
      "status": "planned",
      "origin": "unassigned",
      "details": "This is a broader theorem than the human-approved projective target. Other fiber-support formulations of the literature lemma likewise require separate precise statements and proofs.",
      "leanDeclarations": [],
      "caveats": [
        "Open here describes the recorded formalization scope, not an assertion that this mathematical result is unknown.",
        "None of the completed theorem's dependency chains uses this extension."
      ],
      "dependencies": [],
      "panels": [
        "F"
      ],
      "alternativeDependencies": [],
      "evidence": [],
      "milestoneKinds": [
        "optional"
      ]
    }
  ]
};
