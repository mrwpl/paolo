/* Curated mathematical support, not literal kernel dependency edges. */
window.DIRECTED_JETS_GRAPH = {
  "meta": {
    "title": "Directed bend and break via jets",
    "checkpoint": "60470c97c96a3c65ecc5c28d48a6d97faab48000",
    "updatedAt": "2027-01-02T17:00:03.207188+00:00",
    "manuscriptSha256": "957dc4b9b10405bbe1f238ddea4869f7d17b3bd4e84190b0e8bfdebe3acc9044",
    "edgeMeaning": "Curated mathematical support, supplier → consumer; not the complete Lean import or kernel dependency graph.",
    "limitations": [
      "The same Lean implementation and cached pinned imports were reused. The adviser review did not run a new compiler. No artifact-cleared whole-library build, fresh downloaded-release build or independently implemented proof-kernel check is claimed. The pinned MiyaokaMori-CharZero repository supplies substantial geometry, including punctured cones, normalisation, ruled surfaces, point blowups, special-fibre cycles, intersection numbers and the component-chain argument. No upstream Miyaoka-Mori endpoint or the old general-point endpoint closes the new theorem. Reference paths may contain types inside proof values and do not give a minimal dependency set. The theorem uses the integral-variety convention and classical closed points.",
      "The same Lean implementation and cached pinned imports were used. No independently implemented kernel check, clean downloaded-source build or external human peer review is claimed. The new theorem is over ℂ and asserts general closed-point incidence without tangency. Its contradiction is the graded jet-algebra, generic-nilpotence, double-filtration and convergent generating-series argument; the old bend-and-break endpoint is not called. The explicit torsion-length formula is supporting identification of the Euler-characteristic convention, not an extra endpoint premise. Substantial geometry is supplied by the pinned MiyaokaMori package, including its Stacks-derived modules; Mathlib supplies Luroth and analytic/algebraic foundations. Proof-reference graphs distinguish implementation and signature references and are not minimal dependency certificates."
    ],
    "snapshot": "2027-01-02T17:00:03.207188+00:00 · accepted source snapshot",
    "mainTheorem": "RationalCurves.directed_bend_and_break_every_regular_point",
    "alternativeMainTheorem": "RationalCurves.JetAlgebra.bendAndBreak_jetAlgebra"
  },
  "nodes": [
    {
      "id": "W01",
      "title": "Weighted monomials and determinants",
      "phase": "Weights",
      "status": "verified",
      "dependencies": [],
      "summary": "A finite basis records all monomials of weight m. The determinant of the corresponding polynomial representation is a power of det T; evaluating scalar matrices identifies the exponent cₘ.",
      "detail": "For rank r and k blocks, r cₘ is the sum of the ordinary degrees of all weight-m monomials. The actual bundle comparison is independent of a choice of frame.",
      "leanDeclarations": [
        "RationalCurves.Weights.exponent_from_scalars",
        "RationalCurves.Weights.sheafDeterminant",
        "RationalCurves.Weights.weightedRank"
      ],
      "manuscriptSpans": [
        [
          58,
          77
        ],
        [
          84,
          96
        ]
      ],
      "evidence": [
        {
          "label": "Checked source and method review",
          "summary": "Ordinary/direct checks, standard-only transitive axiom inventories and targeted statement/method review. See the shared verification summary."
        }
      ],
      "milestoneKinds": [
        "definitions"
      ],
      "manuscriptVersion": "Earlier general-point snapshot",
      "manuscriptSha256": "333eb992927173e97b606230dd9583570483a63f5a21f430c0417c171b9a9534"
    },
    {
      "id": "W02",
      "title": "The quotient-swapping involution",
      "phase": "Weights",
      "status": "verified",
      "dependencies": [
        "W01"
      ],
      "summary": "Divide an exponent by L/wq, where L is a common multiple of the weights. Exchanging two quotients preserves total weight and every remainder. This involution makes the quotient averages equal.",
      "detail": "This is the manuscript’s combinatorial argument. The limit is not obtained from a generating function.",
      "leanDeclarations": [
        "RationalCurves.Weights.swapQuotients",
        "RationalCurves.Weights.quotient_average"
      ],
      "manuscriptSpans": [
        [
          96,
          126
        ]
      ],
      "evidence": [
        {
          "label": "Checked source and method review",
          "summary": "Ordinary/direct checks, standard-only transitive axiom inventories and targeted statement/method review. See the shared verification summary."
        }
      ],
      "manuscriptVersion": "Earlier general-point snapshot",
      "manuscriptSha256": "333eb992927173e97b606230dd9583570483a63f5a21f430c0417c171b9a9534"
    },
    {
      "id": "W03",
      "title": "The harmonic limit",
      "phase": "Weights",
      "status": "verified",
      "dependencies": [
        "W01",
        "W02"
      ],
      "summary": "Bound the remainders independently of m, sum over every variable, then divide by m. The bounded error tends to zero, leaving the reciprocal weights.",
      "detail": "The final scalar exponent satisfies cₘ/(m nₘ) → (1/(r k)) Σq 1/wq. Jet weights wq=q give the harmonic sum used to choose the slope.",
      "leanDeclarations": [
        "RationalCurves.Weights.scalar_ratio_bound",
        "RationalCurves.Weights.scalar_limit",
        "RationalCurves.Weights.scalar_strict_twist"
      ],
      "manuscriptSpans": [
        [
          77,
          80
        ],
        [
          129,
          140
        ],
        [
          310,
          312
        ],
        [
          415,
          420
        ]
      ],
      "evidence": [
        {
          "label": "Checked source and method review",
          "summary": "Ordinary/direct checks, standard-only transitive axiom inventories and targeted statement/method review. See the shared verification summary."
        }
      ],
      "manuscriptVersion": "Earlier general-point snapshot",
      "manuscriptSha256": "333eb992927173e97b606230dd9583570483a63f5a21f430c0417c171b9a9534"
    },
    {
      "id": "G01",
      "title": "Polynomial equations and annihilating forms",
      "phase": "Geometry",
      "status": "verified",
      "dependencies": [],
      "summary": "Embed X in projective space. Choose bounded-degree equations and a sufficiently positive twist of the annihilator of V. Their polynomial Euler forms cut out the lifted distribution on the regular locus.",
      "detail": "The embedding, equations and forms are constructed from projectivity and coherence. They are not additional input hypotheses of the theorem.",
      "leanDeclarations": [
        "RationalCurves.Cone.data_exists"
      ],
      "manuscriptSpans": [
        [
          147,
          172
        ]
      ],
      "evidence": [
        {
          "label": "Checked source and method review",
          "summary": "Ordinary/direct checks, standard-only transitive axiom inventories and targeted statement/method review. See the shared verification summary."
        }
      ],
      "milestoneKinds": [
        "definitions"
      ],
      "manuscriptVersion": "Earlier general-point snapshot",
      "manuscriptSha256": "333eb992927173e97b606230dd9583570483a63f5a21f430c0417c171b9a9534"
    },
    {
      "id": "G02",
      "title": "The twisted cone and radial direction",
      "phase": "Geometry",
      "status": "verified",
      "dependencies": [
        "G01",
        "W01"
      ],
      "summary": "Pass to the punctured twisted cone over C × X and lift V. The radial line is the kernel of the map from the lifted distribution E to V, so det E identifies with det V.",
      "detail": "The seed lies over the original curve. The radial exact sequence supplies both the determinant comparison and the later nonradiality argument.",
      "leanDeclarations": [
        "RationalCurves.Cone.Data.radial_seed",
        "RationalCurves.Cone.Data.regular_det"
      ],
      "manuscriptSpans": [
        [
          176,
          212
        ]
      ],
      "evidence": [
        {
          "label": "Checked source and method review",
          "summary": "Ordinary/direct checks, standard-only transitive axiom inventories and targeted statement/method review. See the shared verification summary."
        }
      ],
      "milestoneKinds": [
        "definitions"
      ],
      "manuscriptVersion": "Earlier general-point snapshot",
      "manuscriptSha256": "333eb992927173e97b606230dd9583570483a63f5a21f430c0417c171b9a9534"
    },
    {
      "id": "J01",
      "title": "Actual directed jet congruences",
      "phase": "Jets",
      "status": "verified",
      "dependencies": [
        "G02"
      ],
      "summary": "Write a based polynomial jet P(t). Its coefficients satisfy the equations of the cone modulo tᵏ⁺¹ and the annihilating one-forms modulo tᵏ. These define an actual graded coefficient algebra.",
      "detail": "Truncation, differentiation and specialisation are checked in polynomial rings, including coefficient rings with nilpotents.",
      "leanDeclarations": [
        "RationalCurves.Jets.specialise_universal",
        "RationalCurves.Jets.reparam_derivative"
      ],
      "manuscriptSpans": [
        [
          216,
          231
        ],
        [
          314,
          339
        ]
      ],
      "evidence": [
        {
          "label": "Checked source and method review",
          "summary": "Ordinary/direct checks, standard-only transitive axiom inventories and targeted statement/method review. See the shared verification summary."
        }
      ],
      "milestoneKinds": [
        "definitions"
      ],
      "manuscriptVersion": "Earlier general-point snapshot",
      "manuscriptSha256": "333eb992927173e97b606230dd9583570483a63f5a21f430c0417c171b9a9534"
    },
    {
      "id": "J02",
      "title": "Relative étale coordinates and recursion",
      "phase": "Jets",
      "status": "verified",
      "dependencies": [
        "J01"
      ],
      "summary": "Use relative étale coordinates and express the lifted distribution as a graph. Solve each new transverse coefficient from the earlier coefficients; free coefficients parameterise the directed jets.",
      "detail": "This is the selected version-13 coordinate branch. The recursion divides by q in characteristic zero. When V=TX there are no transverse equations, so that division is unnecessary.",
      "leanDeclarations": [
        "RationalCurves.Jets.recurrence_checked",
        "RationalCurves.Jets.transverse_checked",
        "RationalCurves.Jets.chartMap_compatible"
      ],
      "manuscriptSpans": [
        [
          234,
          269
        ]
      ],
      "evidence": [
        {
          "label": "Checked source and method review",
          "summary": "Ordinary/direct checks, standard-only transitive axiom inventories and targeted statement/method review. See the shared verification summary."
        }
      ],
      "manuscriptVersion": "Earlier general-point snapshot",
      "manuscriptSha256": "333eb992927173e97b606230dd9583570483a63f5a21f430c0417c171b9a9534"
    },
    {
      "id": "J03",
      "title": "Transitions and the weighted determinant",
      "phase": "Jets",
      "status": "verified",
      "dependencies": [
        "J02",
        "W01"
      ],
      "summary": "Changing a chart gives a weighted triangular transformation. Nonlinear terms raise ordinary degree, so the determinant is controlled by the linear action on E.",
      "detail": "The comparison factors through the actual weighted polynomial sheaf on E. The composite is exactly the map later extended over X.",
      "leanDeclarations": [
        "RationalCurves.Cone.Data.compare_weighted",
        "RationalCurves.Cone.Data.open_det_factors"
      ],
      "manuscriptSpans": [
        [
          263,
          269
        ],
        [
          310,
          312
        ],
        [
          341,
          360
        ]
      ],
      "evidence": [
        {
          "label": "Checked source and method review",
          "summary": "Ordinary/direct checks, standard-only transitive axiom inventories and targeted statement/method review. See the shared verification summary."
        }
      ],
      "manuscriptVersion": "Earlier general-point snapshot",
      "manuscriptSha256": "333eb992927173e97b606230dd9583570483a63f5a21f430c0417c171b9a9534"
    },
    {
      "id": "C01",
      "title": "Weighted projectivisation and closure",
      "phase": "Closure",
      "status": "verified",
      "dependencies": [
        "J03"
      ],
      "summary": "Form the ambient weighted projective bundle and take the reduced closure of the directed locus. This produces an integral scheme Y dominating C; OY(k!) is relatively ample.",
      "detail": "Y is an actual geometric closure, not an assumed space with the desired properties.",
      "leanDeclarations": [
        "RationalCurves.Ambient.identify_coordinates",
        "RationalCurves.Ambient.pullTensors_app",
        "RationalCurves.Ambient.identify"
      ],
      "manuscriptSpans": [
        [
          364,
          376
        ]
      ],
      "evidence": [
        {
          "label": "Checked source and method review",
          "summary": "Ordinary/direct checks, standard-only transitive axiom inventories and targeted statement/method review. See the shared verification summary."
        }
      ],
      "milestoneKinds": [
        "definitions"
      ],
      "manuscriptVersion": "Earlier general-point snapshot",
      "manuscriptSha256": "333eb992927173e97b606230dd9583570483a63f5a21f430c0417c171b9a9534"
    },
    {
      "id": "C02",
      "title": "Direct images and restriction",
      "phase": "Closure",
      "status": "verified",
      "dependencies": [
        "C01"
      ],
      "summary": "For divisible m, let Sₘ be the direct image of OY(m). It is torsion-free on the smooth curve and hence locally free. Relative Serre vanishing gives the required ambient restriction surjectivity.",
      "detail": "The comparison is established on the regular part and then related to the actual direct image on the whole curve, including bad fibres.",
      "leanDeclarations": [
        "RationalCurves.Cone.Data.Plot.global_rank",
        "RationalCurves.RelativeSerre.uniform"
      ],
      "manuscriptSpans": [
        [
          377,
          399
        ]
      ],
      "evidence": [
        {
          "label": "Checked source and method review",
          "summary": "Ordinary/direct checks, standard-only transitive axiom inventories and targeted statement/method review. See the shared verification summary."
        }
      ],
      "manuscriptVersion": "Earlier general-point snapshot",
      "manuscriptSha256": "333eb992927173e97b606230dd9583570483a63f5a21f430c0417c171b9a9534"
    },
    {
      "id": "C03",
      "title": "Extend the determinant and bound its degree",
      "phase": "Closure",
      "status": "verified",
      "dependencies": [
        "C02",
        "J03",
        "G02"
      ],
      "summary": "Saturation gives the codimension-two extension needed for the wedge map. Pull it back to C and factor it through det Sₘ. A nonzero map of line bundles bounds the degree.",
      "detail": "The resulting inequality is deg Sₘ ≤ −cₘ d. This step preserves the hypothesis that V need only be regular at the generic point of f(C).",
      "leanDeclarations": [
        "RationalCurves.Cone.Data.Plot.factorization",
        "RationalCurves.Cone.Data.Plot.degree_bound"
      ],
      "manuscriptSpans": [
        [
          401,
          411
        ]
      ],
      "evidence": [
        {
          "label": "Checked source and method review",
          "summary": "Ordinary/direct checks, standard-only transitive axiom inventories and targeted statement/method review. See the shared verification summary."
        }
      ],
      "manuscriptVersion": "Earlier general-point snapshot",
      "manuscriptSha256": "333eb992927173e97b606230dd9583570483a63f5a21f430c0417c171b9a9534"
    },
    {
      "id": "N01",
      "title": "The Serre contradiction and negative curve",
      "phase": "Realisation",
      "status": "verified",
      "dependencies": [
        "C03",
        "W03"
      ],
      "summary": "Choose a rational slope between the two harmonic bounds. For the same sufficiently divisible twist, Serre vanishing generates the direct image at a fibre, forcing its determinant degree to be nonnegative. The scalar degree estimate makes it negative.",
      "detail": "The formal proof expands the numerical curve/ampleness theory behind the manuscript’s nef/ample step. A slope margin and relative ampleness then yield an integral negative curve Γ dominating C. The determinant/Serre argument remains the manuscript’s argument.",
      "leanDeclarations": [
        "RationalCurves.Cone.Data.Plot.not_ample_from_scalars",
        "RationalCurves.Cone.Data.negative_from_scalars"
      ],
      "manuscriptSpans": [
        [
          177,
          178
        ],
        [
          415,
          437
        ]
      ],
      "evidence": [
        {
          "label": "Checked source and method review",
          "summary": "Ordinary/direct checks, standard-only transitive axiom inventories and targeted statement/method review. See the shared verification summary."
        }
      ],
      "manuscriptVersion": "Earlier general-point snapshot",
      "manuscriptSha256": "333eb992927173e97b606230dd9583570483a63f5a21f430c0417c171b9a9534"
    },
    {
      "id": "R01",
      "title": "High jet coefficients vanish",
      "phase": "Realisation",
      "status": "verified",
      "dependencies": [
        "N01"
      ],
      "summary": "Read the coefficient blocks as sections of line bundles on Γ. The negative degree forces every block of weight q>b to vanish.",
      "detail": "The same horizontal curve supplied by N01 is retained throughout the realisation argument.",
      "leanDeclarations": [
        "RationalCurves.Ambient.Block.high",
        "RationalCurves.Cone.Data.polynomial_from_scalars"
      ],
      "manuscriptSpans": [
        [
          439,
          446
        ]
      ],
      "evidence": [
        {
          "label": "Checked source and method review",
          "summary": "Ordinary/direct checks, standard-only transitive axiom inventories and targeted statement/method review. See the shared verification summary."
        }
      ],
      "manuscriptVersion": "Earlier general-point snapshot",
      "manuscriptSha256": "333eb992927173e97b606230dd9583570483a63f5a21f430c0417c171b9a9534"
    },
    {
      "id": "R02",
      "title": "The surviving direction is nonradial",
      "phase": "Realisation",
      "status": "verified",
      "dependencies": [
        "R01",
        "G02"
      ],
      "summary": "If the remaining coefficients were all radial, their map would factor through a trivial bundle. The degree of the inverse twist contradicts this possibility.",
      "detail": "A nonzero minor produces a nonconstant image. Tangency will therefore not be inferred from a zero differential.",
      "leanDeclarations": [
        "RationalCurves.Ambient.Block.nonradial",
        "RationalCurves.Ambient.Block.nonzero_minor"
      ],
      "manuscriptSpans": [
        [
          447,
          451
        ]
      ],
      "evidence": [
        {
          "label": "Checked source and method review",
          "summary": "Ordinary/direct checks, standard-only transitive axiom inventories and targeted statement/method review. See the shared verification summary."
        }
      ],
      "manuscriptVersion": "Earlier general-point snapshot",
      "manuscriptSha256": "333eb992927173e97b606230dd9583570483a63f5a21f430c0417c171b9a9534"
    },
    {
      "id": "R03",
      "title": "Congruences become polynomial identities",
      "phase": "Realisation",
      "status": "verified",
      "dependencies": [
        "R02",
        "G01"
      ],
      "summary": "After the high blocks vanish, P(t) has degree at most b. With k=δb, the degree bounds force the cone and one-form congruences to be exact polynomial identities.",
      "detail": "The surviving jet yields an actual nonconstant affine-line map, over the original field and with the required incidence.",
      "leanDeclarations": [
        "RationalCurves.Cone.Data.Plot.polynomial_open",
        "RationalCurves.Cone.Data.polynomial_from_scalars"
      ],
      "manuscriptSpans": [
        [
          453,
          456
        ]
      ],
      "evidence": [
        {
          "label": "Checked source and method review",
          "summary": "Ordinary/direct checks, standard-only transitive axiom inventories and targeted statement/method review. See the shared verification summary."
        }
      ],
      "manuscriptVersion": "Earlier general-point snapshot",
      "manuscriptSha256": "333eb992927173e97b606230dd9583570483a63f5a21f430c0417c171b9a9534"
    },
    {
      "id": "R04",
      "title": "A rational image curve with intrinsic tangency",
      "phase": "Realisation",
      "status": "verified",
      "dependencies": [
        "R03"
      ],
      "summary": "Extend the map properly to the projective line. Lüroth gives a K-rational image curve. Characteristic-zero separability supplies intrinsic tangency; for the full tangent distribution the condition is automatic.",
      "detail": "Tangency is tested on the image curve’s own function field, with a nonzero direction. General incidence is obtained on one nonempty open of the reduced image.",
      "leanDeclarations": [
        "RationalCurves.TangentAtGeneric",
        "RationalCurves.DirectedThrough",
        "RationalCurves.Cone.Data.Chart.through_directed"
      ],
      "manuscriptSpans": [
        [
          456,
          461
        ]
      ],
      "evidence": [
        {
          "label": "Checked source and method review",
          "summary": "Ordinary/direct checks, standard-only transitive axiom inventories and targeted statement/method review. See the shared verification summary."
        }
      ],
      "manuscriptVersion": "Earlier general-point snapshot",
      "manuscriptSha256": "333eb992927173e97b606230dd9583570483a63f5a21f430c0417c171b9a9534"
    },
    {
      "id": "MAIN",
      "title": "Earlier general-point theorem",
      "phase": "Theorem",
      "status": "verified",
      "dependencies": [
        "R04"
      ],
      "summary": "Assemble the intrinsic input, polynomial construction and directed rational image. Descend the incidence open to the reduced image of C.",
      "detail": "Every closed point of a nonempty Zariski open in f(C) lies on an actual K-rational curve tangent to V. The independent expanded statement spells out degree, regularity, rationality, tangency and incidence. This earlier endpoint is preserved. The stronger every-point theorem is EP10 and does not use this endpoint as its proof.",
      "leanDeclarations": [
        "RationalCurves.directed_bend_and_break",
        "RationalCurves.directed_bend_and_break_expanded"
      ],
      "manuscriptSpans": [
        [
          27,
          34
        ],
        [
          146,
          269
        ],
        [
          310,
          462
        ]
      ],
      "evidence": [
        {
          "label": "Checked source and method review",
          "summary": "Ordinary/direct checks, standard-only transitive axiom inventories and targeted statement/method review. See the shared verification summary."
        }
      ],
      "manuscriptVersion": "Earlier general-point snapshot",
      "manuscriptSha256": "333eb992927173e97b606230dd9583570483a63f5a21f430c0417c171b9a9534"
    },
    {
      "id": "EP01",
      "title": "The every-point statement",
      "phase": "Every point",
      "status": "verified",
      "dependencies": [],
      "summary": "Nonempty image intersection with the subbundle open; preserve original field, universe, positivity and characteristic alternatives.",
      "detail": "The literal and named propositions are definitionally equal. A final audit must also ascribe the actual theorem to each independently.",
      "leanDeclarations": [
        "RationalCurves.EveryPoint.Target",
        "RationalCurves.EveryPoint.Expanded",
        "RationalCurves.EveryPoint.exact_contract"
      ],
      "manuscriptSpans": [
        [
          27,
          35
        ]
      ],
      "manuscriptVersion": "Every-point revision",
      "manuscriptSha256": "957dc4b9b10405bbe1f238ddea4869f7d17b3bd4e84190b0e8bfdebe3acc9044",
      "evidence": [
        {
          "label": "Checked extension and adviser review",
          "summary": "Ordinary/direct source checks, expanded endpoint ascriptions, standard-only transitive axiom inventories and a separate AI adviser statement/method review. The public verification summary records dates and limits."
        }
      ],
      "milestoneKinds": [
        "definitions"
      ]
    },
    {
      "id": "EP02",
      "title": "One generic polynomial over a finite field extension",
      "phase": "Every point",
      "status": "verified",
      "dependencies": [
        "R01",
        "R02",
        "G01"
      ],
      "summary": "Retain one nonconstant polynomial tuple from the geometric generic point of the existing negative horizontal curve; derive a finite field extension containing its coefficients.",
      "detail": "Lift the stalk at the generic point to the residue field of the affine cone. Take a field quotient of the finite type algebra generated by the entries and the inverse minor over the horizontal curve's function field.",
      "leanDeclarations": [
        "RationalCurves.Cone.Data.Plot.Extension.finite_lift",
        "RationalCurves.Cone.Data.Plot.Extension.generic_solution",
        "RationalCurves.Cone.Data.Plot.Extension.solution",
        "RationalCurves.Cone.Data.generic_family",
        "RationalCurves.EveryPoint.finite_character",
        "RationalCurves.EveryPoint.lift_relative",
        "RationalCurves.EveryPoint.lift_stalk",
        "RationalCurves.EveryPoint.polynomial_identities",
        "RationalCurves.EveryPoint.representative_test"
      ],
      "manuscriptSpans": [
        [
          446,
          475
        ]
      ],
      "manuscriptVersion": "Every-point revision",
      "manuscriptSha256": "957dc4b9b10405bbe1f238ddea4869f7d17b3bd4e84190b0e8bfdebe3acc9044",
      "evidence": [
        {
          "label": "Checked extension and adviser review",
          "summary": "Ordinary/direct source checks, expanded endpoint ascriptions, standard-only transitive axiom inventories and a separate AI adviser statement/method review. The public verification summary records dates and limits."
        }
      ]
    },
    {
      "id": "EP03",
      "title": "A finite smooth covering curve",
      "phase": "Every point",
      "status": "verified",
      "dependencies": [
        "EP02"
      ],
      "summary": "Construct its smooth projective curve model B and the finite surjective map g:B→C over the original field.",
      "detail": "Normalize the horizontal curve in the finite coefficient extension. Use perfect-field finiteness even for inseparable extensions, then identify the function field compatibly with the given inclusion.",
      "leanDeclarations": [
        "RationalCurves.Cone.Data.covering_family",
        "RationalCurves.EveryPoint.atGeneric_dominant",
        "RationalCurves.EveryPoint.atGeneric_field",
        "RationalCurves.EveryPoint.finite_model",
        "RationalCurves.EveryPoint.smooth_cover",
        "RationalCurves.EveryPoint.solution_map"
      ],
      "manuscriptSpans": [
        [
          473,
          476
        ]
      ],
      "manuscriptVersion": "Every-point revision",
      "manuscriptSha256": "957dc4b9b10405bbe1f238ddea4869f7d17b3bd4e84190b0e8bfdebe3acc9044",
      "evidence": [
        {
          "label": "Checked extension and adviser review",
          "summary": "Ordinary/direct source checks, expanded endpoint ascriptions, standard-only transitive axiom inventories and a separate AI adviser statement/method review. The public verification summary records dates and limits."
        }
      ]
    },
    {
      "id": "EP04",
      "title": "The marked ruled-surface family",
      "phase": "Every point",
      "status": "verified",
      "dependencies": [
        "EP03"
      ],
      "summary": "Construct the actual rational map B×P1 ⇢ X, nonconstant on a general fibre, agreeing generically with f∘g on B×{0}.",
      "detail": "On the trivial ruled surface over the finite cover the translated affine parameter is transcendental over the base function field. Evaluating the polynomial family in the stalk of the zero section and spreading the point gives the partial map. A projective ratio distinguishes the generic image from the marked value.",
      "leanDeclarations": [
        "RationalCurves.Cone.Data.Chart.local_cone",
        "RationalCurves.Cone.Data.Chart.local_family",
        "RationalCurves.Cone.Data.Chart.local_lift",
        "RationalCurves.Cone.Data.Chart.marked_map",
        "RationalCurves.Cone.Data.Chart.marked_surface",
        "RationalCurves.Cone.Data.Chart.moving_family",
        "RationalCurves.EveryPoint.coordinate_injective",
        "RationalCurves.EveryPoint.diagonal_distinct",
        "RationalCurves.EveryPoint.line_coordinate",
        "RationalCurves.EveryPoint.marked_into_field",
        "RationalCurves.EveryPoint.marked_variable"
      ],
      "manuscriptSpans": [
        [
          476,
          481
        ]
      ],
      "manuscriptVersion": "Every-point revision",
      "manuscriptSha256": "957dc4b9b10405bbe1f238ddea4869f7d17b3bd4e84190b0e8bfdebe3acc9044",
      "evidence": [
        {
          "label": "Checked extension and adviser review",
          "summary": "Ordinary/direct source checks, expanded endpoint ascriptions, standard-only transitive axiom inventories and a separate AI adviser statement/method review. The public verification summary records dates and limits."
        }
      ]
    },
    {
      "id": "EP05",
      "title": "Resolve and retain the section",
      "phase": "Every point",
      "status": "verified",
      "dependencies": [
        "EP04"
      ],
      "summary": "Resolve by point blowups, construct p:S→B and h:S→X, and prove the strict transform gives σ with p∘σ=id and h∘σ=f∘g.",
      "detail": "Resolve by point blowups avoiding only the domain of the partial map. Lift the generic mark, extend over every DVR of the smooth base, and prove the identities of morphisms by separatedness.",
      "leanDeclarations": [
        "RationalCurves.Cone.Data.Chart.after_dominant",
        "RationalCurves.Cone.Data.Chart.resolved_family",
        "RationalCurves.EveryPoint.extend_generic",
        "RationalCurves.EveryPoint.lift_mark",
        "RationalCurves.EveryPoint.resolve_marked",
        "RationalCurves.EveryPoint.stays_moving"
      ],
      "manuscriptSpans": [
        [
          482,
          485
        ]
      ],
      "manuscriptVersion": "Every-point revision",
      "manuscriptSha256": "957dc4b9b10405bbe1f238ddea4869f7d17b3bd4e84190b0e8bfdebe3acc9044",
      "evidence": [
        {
          "label": "Checked extension and adviser review",
          "summary": "Ordinary/direct source checks, expanded endpoint ascriptions, standard-only transitive axiom inventories and a separate AI adviser statement/method review. The public verification summary records dates and limits."
        }
      ]
    },
    {
      "id": "EP06",
      "title": "Connected rational special fibres",
      "phase": "Every point",
      "status": "verified",
      "dependencies": [
        "EP05"
      ],
      "summary": "For every closed y, construct the fibre cycle Σ e_i D_i, connected support, positive multiplicities and actual rational components.",
      "detail": "Apply the ruled-surface fibre theorem along the actual tower with its open set of isomorphism. The resulting cycle retains all positive multiplicities and has connected support covered by smooth rational components.",
      "leanDeclarations": [
        "RationalCurves.EveryPoint.special_fibres"
      ],
      "manuscriptSpans": [
        [
          488,
          491
        ]
      ],
      "manuscriptVersion": "Every-point revision",
      "manuscriptSha256": "957dc4b9b10405bbe1f238ddea4869f7d17b3bd4e84190b0e8bfdebe3acc9044",
      "evidence": [
        {
          "label": "Checked extension and adviser review",
          "summary": "Ordinary/direct source checks, expanded endpoint ascriptions, standard-only transitive axiom inventories and a separate AI adviser statement/method review. The public verification summary records dates and limits."
        }
      ]
    },
    {
      "id": "EP07",
      "title": "The first noncontracted component",
      "phase": "Every point",
      "status": "verified",
      "dependencies": [
        "EP06"
      ],
      "summary": "Use constancy of positive fibre degree and a chain starting at σ(y); choose the first noncontracted component through x.",
      "detail": "Compare the map with the section value on closed points above every dense open. Use nefness and one moving component for positive degree, numerical equivalence to transfer that degree, and a chain from the marked section to the first moving component.",
      "leanDeclarations": [
        "RationalCurves.EveryPoint.closed_motion",
        "RationalCurves.EveryPoint.detects_motion",
        "RationalCurves.EveryPoint.fibre_positive",
        "RationalCurves.EveryPoint.first_component",
        "RationalCurves.EveryPoint.moving_component"
      ],
      "manuscriptSpans": [
        [
          491,
          499
        ]
      ],
      "manuscriptVersion": "Every-point revision",
      "manuscriptSha256": "957dc4b9b10405bbe1f238ddea4869f7d17b3bd4e84190b0e8bfdebe3acc9044",
      "evidence": [
        {
          "label": "Checked extension and adviser review",
          "summary": "Ordinary/direct source checks, expanded endpoint ascriptions, standard-only transitive axiom inventories and a separate AI adviser statement/method review. The public verification summary records dates and limits."
        }
      ]
    },
    {
      "id": "EP08",
      "title": "Tangency through multiple components",
      "phase": "Every point",
      "status": "verified",
      "dependencies": [
        "EP02",
        "EP05",
        "EP06"
      ],
      "summary": "In characteristic zero, derive h*ω∧d(p*z)=0 and specialize with p*z=u v^e, cancelling v^(e−1); no reduced-fibre assumption.",
      "detail": "Derive the wedge identity by testing vertical derivatives in the surface function field. At the generic point of the component, evaluate on lifts of tangent and normal tests, factor the pulled back uniformizer as u v^e with e positive, cancel v^(e−1) in the DVR and reduce. Characteristic zero makes the multiplicity invertible in the residue field.",
      "leanDeclarations": [
        "RationalCurves.EveryPoint.base_parameter",
        "RationalCurves.EveryPoint.cancel_fibre_power",
        "RationalCurves.EveryPoint.curve_stalk",
        "RationalCurves.EveryPoint.kills_change_chart",
        "RationalCurves.EveryPoint.lift_residue_tangent",
        "RationalCurves.EveryPoint.normal_vector",
        "RationalCurves.EveryPoint.on_component",
        "RationalCurves.EveryPoint.paired_values",
        "RationalCurves.EveryPoint.parameter_derivative",
        "RationalCurves.EveryPoint.reduce_normal",
        "RationalCurves.EveryPoint.restrict_annihilator",
        "RationalCurves.EveryPoint.specialize_forms",
        "RationalCurves.EveryPoint.stalk_smooth",
        "RationalCurves.EveryPoint.vertical_chain",
        "RationalCurves.EveryPoint.vertical_form",
        "RationalCurves.EveryPoint.vertical_generic",
        "RationalCurves.EveryPoint.vertical_of_parameter",
        "RationalCurves.EveryPoint.vertical_wedge"
      ],
      "manuscriptSpans": [
        [
          501,
          515
        ]
      ],
      "manuscriptVersion": "Every-point revision",
      "manuscriptSha256": "957dc4b9b10405bbe1f238ddea4869f7d17b3bd4e84190b0e8bfdebe3acc9044",
      "evidence": [
        {
          "label": "Checked extension and adviser review",
          "summary": "Ordinary/direct source checks, expanded endpoint ascriptions, standard-only transitive axiom inventories and a separate AI adviser statement/method review. The public verification summary records dates and limits."
        }
      ]
    },
    {
      "id": "EP09",
      "title": "The intrinsic rational image over K",
      "phase": "Every point",
      "status": "verified",
      "dependencies": [
        "EP07",
        "EP08"
      ],
      "summary": "Apply original-field rationality and intrinsic tangent definitions; retain the full tangent case in arbitrary characteristic without vacuous zero differential.",
      "detail": "Use the proper integral image of the component. Embed its field over K into K(t) and apply Lüroth. Show a nonzero image derivation on an affine function. Descend the test by separability in characteristic zero, and use the actual isomorphism onto the tangent sheaf in the other case.",
      "leanDeclarations": [
        "RationalCurves.EveryPoint.component_image",
        "RationalCurves.EveryPoint.directed_component",
        "RationalCurves.EveryPoint.extend_image",
        "RationalCurves.EveryPoint.image_direction",
        "RationalCurves.EveryPoint.image_rational",
        "RationalCurves.EveryPoint.kills_down",
        "RationalCurves.EveryPoint.line_field",
        "RationalCurves.EveryPoint.nonzero_direction",
        "RationalCurves.EveryPoint.regular_chart"
      ],
      "manuscriptSpans": [
        [
          496,
          502
        ],
        [
          515,
          518
        ]
      ],
      "manuscriptVersion": "Every-point revision",
      "manuscriptSha256": "957dc4b9b10405bbe1f238ddea4869f7d17b3bd4e84190b0e8bfdebe3acc9044",
      "evidence": [
        {
          "label": "Checked extension and adviser review",
          "summary": "Ordinary/direct source checks, expanded endpoint ascriptions, standard-only transitive axiom inventories and a separate AI adviser statement/method review. The public verification summary records dates and limits."
        }
      ]
    },
    {
      "id": "EP10",
      "title": "Directed curves through every regular image point",
      "phase": "Every point",
      "status": "verified",
      "dependencies": [
        "EP01",
        "EP09"
      ],
      "summary": "Prove every closed point of f(C)∩regular(V) has DirectedThrough; ordinary/direct checks, standard-only transitive axioms and a method/dependency review.",
      "detail": "Construct a single covering family before choosing the point, take a closed point over it, and apply the component result. Verify by ascription to the named and fully expanded statements, separate direct replay, transitive axiom output, and matching proof dependency graphs.",
      "leanDeclarations": [
        "RationalCurves.EveryPoint.every_fibre",
        "RationalCurves.directed_bend_and_break_every_regular_point",
        "RationalCurves.every_point_expanded",
        "RationalCurves.every_point_named"
      ],
      "manuscriptSpans": [
        [
          27,
          35
        ],
        [
          470,
          518
        ]
      ],
      "manuscriptVersion": "Every-point revision",
      "manuscriptSha256": "957dc4b9b10405bbe1f238ddea4869f7d17b3bd4e84190b0e8bfdebe3acc9044",
      "evidence": [
        {
          "label": "Checked extension and adviser review",
          "summary": "Ordinary/direct source checks, expanded endpoint ascriptions, standard-only transitive axiom inventories and a separate AI adviser statement/method review. The public verification summary records dates and limits."
        }
      ]
    },
    {
      "id": "JA01",
      "title": "Complex-field statement and degree dictionary",
      "phase": "Algebra of jets",
      "status": "verified",
      "dependencies": [],
      "summary": "Exact nonconstant complex-field statement; anticanonical intersection equals the degree of the pulled-back tangent determinant.",
      "detail": "Exact nonconstant complex-field statement; anticanonical intersection equals the degree of the pulled-back tangent determinant.",
      "leanDeclarations": [
        "RationalCurves.JetAlgebra.BendAndBreakStatement",
        "RationalCurves.JetAlgebra.anticanonical_degree_spec"
      ],
      "manuscriptSpans": [
        [
          21,
          25
        ]
      ],
      "manuscriptVersion": "Algebra-of-jets alternative",
      "manuscriptSha256": "2b314d53e1742adee14fb4b9194ee5864e1acee4a9bcdd9ad423df20c053e52b",
      "evidence": [
        {
          "label": "Source-matched ordinary/direct checks and method review",
          "summary": "The alternative algebra-of-jets proof has 361 additive mathematical/audit modules, 96 source-matched ordinary/direct audit groups and 663 distinct standard-only named inventories. Its named endpoint, independently expanded endpoint and actual checked-body method graph passed ordinary compilation and separate direct replay. The original constants, actual integral rational image, general-image open and torsion local-length convention are checked. The current Codex author reviewed statement, manuscript method and dependencies. The earlier directed general-point and every-point evidence is retained separately. The same Lean implementation and cached pinned imports were used. No independently implemented kernel check, clean downloaded-source build or external human peer review is claimed. The new theorem is over ℂ and asserts general closed-point incidence without tangency. Its contradiction is the graded jet-algebra, generic-nilpotence, double-filtration and convergent generating-series argument; the old bend-and-break endpoint is not called. The explicit torsion-length formula is supporting identification of the Euler-characteristic convention, not an extra endpoint premise. Substantial geometry is supplied by the pinned MiyaokaMori package, including its Stacks-derived modules; Mathlib supplies Luroth and analytic/algebraic foundations. Proof-reference graphs distinguish implementation and signature references and are not minimal dependency certificates."
        }
      ],
      "milestoneKinds": [
        "definitions"
      ]
    },
    {
      "id": "JA02",
      "title": "Twisted cone and harmonic parameter choice",
      "phase": "Algebra of jets",
      "status": "verified",
      "dependencies": [
        "JA01"
      ],
      "summary": "The actual twisted cone has its radial tangent sequence. Hyperplane positivity and k=delta*b follow from the original hypotheses.",
      "detail": "The actual twisted cone has its radial tangent sequence. Hyperplane positivity and k=delta*b follow from the original hypotheses.",
      "leanDeclarations": [
        "RationalCurves.JetAlgebra.fullConeVectorBundle",
        "RationalCurves.JetAlgebra.exists_harmonic_parameter"
      ],
      "manuscriptSpans": [
        [
          29,
          36
        ]
      ],
      "manuscriptVersion": "Algebra-of-jets alternative",
      "manuscriptSha256": "2b314d53e1742adee14fb4b9194ee5864e1acee4a9bcdd9ad423df20c053e52b",
      "evidence": [
        {
          "label": "Source-matched ordinary/direct checks and method review",
          "summary": "The alternative algebra-of-jets proof has 361 additive mathematical/audit modules, 96 source-matched ordinary/direct audit groups and 663 distinct standard-only named inventories. Its named endpoint, independently expanded endpoint and actual checked-body method graph passed ordinary compilation and separate direct replay. The original constants, actual integral rational image, general-image open and torsion local-length convention are checked. The current Codex author reviewed statement, manuscript method and dependencies. The earlier directed general-point and every-point evidence is retained separately. The same Lean implementation and cached pinned imports were used. No independently implemented kernel check, clean downloaded-source build or external human peer review is claimed. The new theorem is over ℂ and asserts general closed-point incidence without tangency. Its contradiction is the graded jet-algebra, generic-nilpotence, double-filtration and convergent generating-series argument; the old bend-and-break endpoint is not called. The explicit torsion-length formula is supporting identification of the Euler-characteristic convention, not an extra endpoint premise. Substantial geometry is supplied by the pinned MiyaokaMori package, including its Stacks-derived modules; Mathlib supplies Luroth and analytic/algebraic foundations. Proof-reference graphs distinguish implementation and signature references and are not minimal dependency certificates."
        }
      ]
    },
    {
      "id": "JA03",
      "title": "Actual graded jet algebra and symmetric zero fibre",
      "phase": "Algebra of jets",
      "status": "verified",
      "dependencies": [
        "JA02"
      ],
      "summary": "Actual coordinate algebra, smooth weighted-polynomial charts, augmentation filtration and glued symmetric zero fibre.",
      "detail": "Actual coordinate algebra, smooth weighted-polynomial charts, augmentation filtration and glued symmetric zero fibre.",
      "leanDeclarations": [
        "RationalCurves.JetAlgebra.fullJetAlgebra",
        "RationalCurves.JetAlgebra.globalJet_rank_formula",
        "RationalCurves.JetAlgebra.globalJet_degree_formula"
      ],
      "manuscriptSpans": [
        [
          38,
          48
        ]
      ],
      "manuscriptVersion": "Algebra-of-jets alternative",
      "manuscriptSha256": "2b314d53e1742adee14fb4b9194ee5864e1acee4a9bcdd9ad423df20c053e52b",
      "evidence": [
        {
          "label": "Source-matched ordinary/direct checks and method review",
          "summary": "The alternative algebra-of-jets proof has 361 additive mathematical/audit modules, 96 source-matched ordinary/direct audit groups and 663 distinct standard-only named inventories. Its named endpoint, independently expanded endpoint and actual checked-body method graph passed ordinary compilation and separate direct replay. The original constants, actual integral rational image, general-image open and torsion local-length convention are checked. The current Codex author reviewed statement, manuscript method and dependencies. The earlier directed general-point and every-point evidence is retained separately. The same Lean implementation and cached pinned imports were used. No independently implemented kernel check, clean downloaded-source build or external human peer review is claimed. The new theorem is over ℂ and asserts general closed-point incidence without tangency. Its contradiction is the graded jet-algebra, generic-nilpotence, double-filtration and convergent generating-series argument; the old bend-and-break endpoint is not called. The explicit torsion-length formula is supporting identification of the Euler-characteristic convention, not an extra endpoint premise. Substantial geometry is supplied by the pinned MiyaokaMori package, including its Stacks-derived modules; Mathlib supplies Luroth and analytic/algebraic foundations. Proof-reference graphs distinguish implementation and signature references and are not minimal dependency certificates."
        }
      ]
    },
    {
      "id": "JA04",
      "title": "Convergent rank and degree generating series",
      "phase": "Algebra of jets",
      "status": "verified",
      "dependencies": [
        "JA03"
      ],
      "summary": "Count weighted monomials and line degrees; prove the convergent rank, weighted-rank and degree series.",
      "detail": "Count weighted monomials and line degrees; prove the convergent rank, weighted-rank and degree series.",
      "leanDeclarations": [
        "RationalCurves.JetAlgebra.globalJet_rank_series",
        "RationalCurves.JetAlgebra.globalJet_weighted_rank_series",
        "RationalCurves.JetAlgebra.globalJet_degree_series"
      ],
      "manuscriptSpans": [
        [
          49,
          58
        ]
      ],
      "manuscriptVersion": "Algebra-of-jets alternative",
      "manuscriptSha256": "2b314d53e1742adee14fb4b9194ee5864e1acee4a9bcdd9ad423df20c053e52b",
      "evidence": [
        {
          "label": "Source-matched ordinary/direct checks and method review",
          "summary": "The alternative algebra-of-jets proof has 361 additive mathematical/audit modules, 96 source-matched ordinary/direct audit groups and 663 distinct standard-only named inventories. Its named endpoint, independently expanded endpoint and actual checked-body method graph passed ordinary compilation and separate direct replay. The original constants, actual integral rational image, general-image open and torsion local-length convention are checked. The current Codex author reviewed statement, manuscript method and dependencies. The earlier directed general-point and every-point evidence is retained separately. The same Lean implementation and cached pinned imports were used. No independently implemented kernel check, clean downloaded-source build or external human peer review is claimed. The new theorem is over ℂ and asserts general closed-point incidence without tangency. Its contradiction is the graded jet-algebra, generic-nilpotence, double-filtration and convergent generating-series argument; the old bend-and-break endpoint is not called. The explicit torsion-length formula is supporting identification of the Euler-characteristic convention, not an extra endpoint premise. Substantial geometry is supplied by the pinned MiyaokaMori package, including its Stacks-derived modules; Mathlib supplies Luroth and analytic/algebraic foundations. Proof-reference graphs distinguish implementation and signature references and are not minimal dependency certificates."
        }
      ]
    },
    {
      "id": "JA05",
      "title": "High and radial ideals and the radial quotient",
      "phase": "Algebra of jets",
      "status": "verified",
      "dependencies": [
        "JA03"
      ],
      "summary": "Actual coefficient and alternating-minor maps define I and J. Two-sided affine dictionaries identify the radial quotient and coherent mixed factors.",
      "detail": "Actual coefficient and alternating-minor maps define I and J. Two-sided affine dictionaries identify the radial quotient and coherent mixed factors.",
      "leanDeclarations": [
        "RationalCurves.JetAlgebra.fullRelationQuotientIso",
        "RationalCurves.JetAlgebra.fullRelationPowerComplex_exact"
      ],
      "manuscriptSpans": [
        [
          60,
          66
        ]
      ],
      "manuscriptVersion": "Algebra-of-jets alternative",
      "manuscriptSha256": "2b314d53e1742adee14fb4b9194ee5864e1acee4a9bcdd9ad423df20c053e52b",
      "evidence": [
        {
          "label": "Source-matched ordinary/direct checks and method review",
          "summary": "The alternative algebra-of-jets proof has 361 additive mathematical/audit modules, 96 source-matched ordinary/direct audit groups and 663 distinct standard-only named inventories. Its named endpoint, independently expanded endpoint and actual checked-body method graph passed ordinary compilation and separate direct replay. The original constants, actual integral rational image, general-image open and torsion local-length convention are checked. The current Codex author reviewed statement, manuscript method and dependencies. The earlier directed general-point and every-point evidence is retained separately. The same Lean implementation and cached pinned imports were used. No independently implemented kernel check, clean downloaded-source build or external human peer review is claimed. The new theorem is over ℂ and asserts general closed-point incidence without tangency. Its contradiction is the graded jet-algebra, generic-nilpotence, double-filtration and convergent generating-series argument; the old bend-and-break endpoint is not called. The explicit torsion-length formula is supporting identification of the Euler-characteristic convention, not an extra endpoint premise. Substantial geometry is supplied by the pinned MiyaokaMori package, including its Stacks-derived modules; Mathlib supplies Luroth and analytic/algebraic foundations. Proof-reference graphs distinguish implementation and signature references and are not minimal dependency certificates."
        }
      ]
    },
    {
      "id": "JA06",
      "title": "Generic nilpotence and actual rank-zero tail",
      "phase": "Algebra of jets",
      "status": "verified",
      "dependencies": [
        "JA05"
      ],
      "summary": "Nondensity gives a cleared nonzero denominator and a radial ideal power containment. Actual generic stalks then give a uniform rank-zero tail.",
      "detail": "Nondensity gives a cleared nonzero denominator and a radial ideal power containment. Actual generic stalks then give a uniform rank-zero tail.",
      "leanDeclarations": [
        "RationalCurves.JetAlgebra.fullDoubleFactor_rank_tail_of_nondense"
      ],
      "manuscriptSpans": [
        [
          66,
          69
        ]
      ],
      "manuscriptVersion": "Algebra-of-jets alternative",
      "manuscriptSha256": "2b314d53e1742adee14fb4b9194ee5864e1acee4a9bcdd9ad423df20c053e52b",
      "evidence": [
        {
          "label": "Source-matched ordinary/direct checks and method review",
          "summary": "The alternative algebra-of-jets proof has 361 additive mathematical/audit modules, 96 source-matched ordinary/direct audit groups and 663 distinct standard-only named inventories. Its named endpoint, independently expanded endpoint and actual checked-body method graph passed ordinary compilation and separate direct replay. The original constants, actual integral rational image, general-image open and torsion local-length convention are checked. The current Codex author reviewed statement, manuscript method and dependencies. The earlier directed general-point and every-point evidence is retained separately. The same Lean implementation and cached pinned imports were used. No independently implemented kernel check, clean downloaded-source build or external human peer review is claimed. The new theorem is over ℂ and asserts general closed-point incidence without tangency. Its contradiction is the graded jet-algebra, generic-nilpotence, double-filtration and convergent generating-series argument; the old bend-and-break endpoint is not called. The explicit torsion-length formula is supporting identification of the Euler-characteristic convention, not an extra endpoint premise. Substantial geometry is supplied by the pinned MiyaokaMori package, including its Stacks-derived modules; Mathlib supplies Luroth and analytic/algebraic foundations. Proof-reference graphs distinguish implementation and signature references and are not minimal dependency certificates."
        }
      ]
    },
    {
      "id": "JA07",
      "title": "Double-filtration bound including torsion lengths",
      "phase": "Algebra of jets",
      "status": "verified",
      "dependencies": [
        "JA05",
        "JA06"
      ],
      "summary": "Actual finite negative-line word epimorphisms give the double-factor degree bound. Torsion is retained; its degree is explicitly the sum of finite actual local lengths.",
      "detail": "Actual finite negative-line word epimorphisms give the double-factor degree bound. Torsion is retained; its degree is explicitly the sum of finite actual local lengths.",
      "leanDeclarations": [
        "RationalCurves.JetAlgebra.fullCoherentDoubleFactor_degree_lower_bound",
        "RationalCurves.JetAlgebra.fullVector_coefficient_bound_of_rank_tail",
        "RationalCurves.JetAlgebra.coherentDegree_all_torsion_lengths",
        "RationalCurves.JetAlgebra.torsion_stalk_length_finite"
      ],
      "manuscriptSpans": [
        [
          70,
          84
        ]
      ],
      "manuscriptVersion": "Algebra-of-jets alternative",
      "manuscriptSha256": "2b314d53e1742adee14fb4b9194ee5864e1acee4a9bcdd9ad423df20c053e52b",
      "evidence": [
        {
          "label": "Source-matched ordinary/direct checks and method review",
          "summary": "The alternative algebra-of-jets proof has 361 additive mathematical/audit modules, 96 source-matched ordinary/direct audit groups and 663 distinct standard-only named inventories. Its named endpoint, independently expanded endpoint and actual checked-body method graph passed ordinary compilation and separate direct replay. The original constants, actual integral rational image, general-image open and torsion local-length convention are checked. The current Codex author reviewed statement, manuscript method and dependencies. The earlier directed general-point and every-point evidence is retained separately. The same Lean implementation and cached pinned imports were used. No independently implemented kernel check, clean downloaded-source build or external human peer review is claimed. The new theorem is over ℂ and asserts general closed-point incidence without tangency. Its contradiction is the graded jet-algebra, generic-nilpotence, double-filtration and convergent generating-series argument; the old bend-and-break endpoint is not called. The explicit torsion-length formula is supporting identification of the Euler-characteristic convention, not an extra endpoint premise. Substantial geometry is supplied by the pinned MiyaokaMori package, including its Stacks-derived modules; Mathlib supplies Luroth and analytic/algebraic foundations. Proof-reference graphs distinguish implementation and signature references and are not minimal dependency certificates."
        }
      ]
    },
    {
      "id": "JA08",
      "title": "Generating-series contradiction and nonradial open",
      "phase": "Algebra of jets",
      "status": "verified",
      "dependencies": [
        "JA02",
        "JA04",
        "JA07"
      ],
      "summary": "Sum the coefficient bound for 0<z<1 and take the prescribed limit. The harmonic contradiction gives density; constructibility gives a genuine open.",
      "detail": "Sum the coefficient bound for 0<z<1 and take the prescribed limit. The harmonic contradiction gives density; constructibility gives a genuine open.",
      "leanDeclarations": [
        "RationalCurves.JetAlgebra.no_filtration_bound",
        "RationalCurves.JetAlgebra.fullAffineNonradialImage_dense",
        "RationalCurves.JetAlgebra.exists_fullNonradial_jet_chart"
      ],
      "manuscriptSpans": [
        [
          85,
          89
        ]
      ],
      "manuscriptVersion": "Algebra-of-jets alternative",
      "manuscriptSha256": "2b314d53e1742adee14fb4b9194ee5864e1acee4a9bcdd9ad423df20c053e52b",
      "evidence": [
        {
          "label": "Source-matched ordinary/direct checks and method review",
          "summary": "The alternative algebra-of-jets proof has 361 additive mathematical/audit modules, 96 source-matched ordinary/direct audit groups and 663 distinct standard-only named inventories. Its named endpoint, independently expanded endpoint and actual checked-body method graph passed ordinary compilation and separate direct replay. The original constants, actual integral rational image, general-image open and torsion local-length convention are checked. The current Codex author reviewed statement, manuscript method and dependencies. The earlier directed general-point and every-point evidence is retained separately. The same Lean implementation and cached pinned imports were used. No independently implemented kernel check, clean downloaded-source build or external human peer review is claimed. The new theorem is over ℂ and asserts general closed-point incidence without tangency. Its contradiction is the graded jet-algebra, generic-nilpotence, double-filtration and convergent generating-series argument; the old bend-and-break endpoint is not called. The explicit torsion-length formula is supporting identification of the Euler-characteristic convention, not an extra endpoint premise. Substantial geometry is supplied by the pinned MiyaokaMori package, including its Stacks-derived modules; Mathlib supplies Luroth and analytic/algebraic foundations. Proof-reference graphs distinguish implementation and signature references and are not minimal dependency certificates."
        }
      ]
    },
    {
      "id": "JA09",
      "title": "Actual polynomial parameter and rational integral image",
      "phase": "Algebra of jets",
      "status": "verified",
      "dependencies": [
        "JA08"
      ],
      "summary": "Actual field-preserving characters give bounded polynomials satisfying the equations as identities. A surviving minor proves nonconstancy; proper extension and Luroth give an actual rational integral image.",
      "detail": "Actual field-preserving characters give bounded polynomials satisfying the equations as identities. A surviving minor proves nonconstancy; proper extension and Luroth give an actual rational integral image.",
      "leanDeclarations": [
        "RationalCurves.JetAlgebra.fullCharacter_nonconstant_parameter",
        "RationalCurves.JetAlgebra.projectiveImageCurve_rational",
        "RationalCurves.JetAlgebra.source_open_to_image_open"
      ],
      "manuscriptSpans": [
        [
          89,
          93
        ]
      ],
      "manuscriptVersion": "Algebra-of-jets alternative",
      "manuscriptSha256": "2b314d53e1742adee14fb4b9194ee5864e1acee4a9bcdd9ad423df20c053e52b",
      "evidence": [
        {
          "label": "Source-matched ordinary/direct checks and method review",
          "summary": "The alternative algebra-of-jets proof has 361 additive mathematical/audit modules, 96 source-matched ordinary/direct audit groups and 663 distinct standard-only named inventories. Its named endpoint, independently expanded endpoint and actual checked-body method graph passed ordinary compilation and separate direct replay. The original constants, actual integral rational image, general-image open and torsion local-length convention are checked. The current Codex author reviewed statement, manuscript method and dependencies. The earlier directed general-point and every-point evidence is retained separately. The same Lean implementation and cached pinned imports were used. No independently implemented kernel check, clean downloaded-source build or external human peer review is claimed. The new theorem is over ℂ and asserts general closed-point incidence without tangency. Its contradiction is the graded jet-algebra, generic-nilpotence, double-filtration and convergent generating-series argument; the old bend-and-break endpoint is not called. The explicit torsion-length formula is supporting identification of the Euler-characteristic convention, not an extra endpoint premise. Substantial geometry is supplied by the pinned MiyaokaMori package, including its Stacks-derived modules; Mathlib supplies Luroth and analytic/algebraic foundations. Proof-reference graphs distinguish implementation and signature references and are not minimal dependency certificates."
        }
      ]
    },
    {
      "id": "JA10",
      "title": "Alternative bend-and-break theorem",
      "phase": "Algebra of jets",
      "status": "verified",
      "dependencies": [
        "JA01",
        "JA09"
      ],
      "summary": "The exact named and independently expanded complex-field endpoints, separate direct replay, permitted transitive axioms and checked-body method review.",
      "detail": "The exact named and independently expanded complex-field endpoints, separate direct replay, permitted transitive axioms and checked-body method review.",
      "leanDeclarations": [
        "RationalCurves.JetAlgebra.bendAndBreak_jetAlgebra",
        "RationalCurves.JetAlgebra.bendAndBreak_jetAlgebra_expanded"
      ],
      "manuscriptSpans": [
        [
          21,
          93
        ]
      ],
      "manuscriptVersion": "Algebra-of-jets alternative",
      "manuscriptSha256": "2b314d53e1742adee14fb4b9194ee5864e1acee4a9bcdd9ad423df20c053e52b",
      "evidence": [
        {
          "label": "Source-matched ordinary/direct checks and method review",
          "summary": "The alternative algebra-of-jets proof has 361 additive mathematical/audit modules, 96 source-matched ordinary/direct audit groups and 663 distinct standard-only named inventories. Its named endpoint, independently expanded endpoint and actual checked-body method graph passed ordinary compilation and separate direct replay. The original constants, actual integral rational image, general-image open and torsion local-length convention are checked. The current Codex author reviewed statement, manuscript method and dependencies. The earlier directed general-point and every-point evidence is retained separately. The same Lean implementation and cached pinned imports were used. No independently implemented kernel check, clean downloaded-source build or external human peer review is claimed. The new theorem is over ℂ and asserts general closed-point incidence without tangency. Its contradiction is the graded jet-algebra, generic-nilpotence, double-filtration and convergent generating-series argument; the old bend-and-break endpoint is not called. The explicit torsion-length formula is supporting identification of the Euler-characteristic convention, not an extra endpoint premise. Substantial geometry is supplied by the pinned MiyaokaMori package, including its Stacks-derived modules; Mathlib supplies Luroth and analytic/algebraic foundations. Proof-reference graphs distinguish implementation and signature references and are not minimal dependency certificates."
        }
      ]
    }
  ]
};
