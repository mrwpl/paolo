/* Curated mathematical support, not literal kernel dependency edges. */
window.DIRECTED_JETS_GRAPH = {
  "meta": {
    "title": "Directed bend and break via jets",
    "checkpoint": "4d861253d4504a08943dce923e70b298542e4c9f",
    "updatedAt": "2026-12-28T23:38:03.414435+00:00",
    "manuscriptSha256": "333eb992927173e97b606230dd9583570483a63f5a21f430c0417c171b9a9534",
    "edgeMeaning": "Curated mathematical support, supplier → consumer; not the complete Lean import or kernel dependency graph.",
    "limitations": [
      "The same Lean implementation and cached pinned upstream imports were reused. No artifact-cleared whole-library build, fresh downloaded-release build or independently implemented proof-kernel check is claimed. Reference paths may include types inside proof bodies and do not alone certify mathematical fidelity. The manuscript uses the integral-variety convention. The proof uses its selected relative-etale coordinate branch, with a numerical-ampleness expansion at N01."
    ],
    "snapshot": "2026-12-28T23:38:03.414435+00:00 · accepted source snapshot"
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
      ]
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
      ]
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
      ]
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
      ]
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
      ]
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
      ]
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
      ]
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
      ]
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
      ]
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
      ]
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
      ]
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
      ]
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
      ]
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
      ]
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
      ]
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
      ]
    },
    {
      "id": "MAIN",
      "title": "Directed bend and break",
      "phase": "Theorem",
      "status": "verified",
      "dependencies": [
        "R04"
      ],
      "summary": "Assemble the intrinsic input, polynomial construction and directed rational image. Descend the incidence open to the reduced image of C.",
      "detail": "Every closed point of a nonempty Zariski open in f(C) lies on an actual K-rational curve tangent to V. The independent expanded statement spells out degree, regularity, rationality, tangency and incidence.",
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
      ]
    }
  ]
};
