# Directed bend and break via directed jets

This source release formalises Paolo Cascini's version-13 proof, including the stronger every-point revision.

The main theorem is `RationalCurves.directed_bend_and_break_every_regular_point`. Import `RationalCurves.EveryPoint.Main`. Its named and independently expanded statement checks are in `RationalCurves.EveryPoint.MainAudit`; `RationalCurves.EveryPoint.MethodAudit` inspects the proof-reference graph.

The earlier general-point theorem is retained as `RationalCurves.directed_bend_and_break`, with import `RationalCurves.DirectedBendAndBreak`. The earlier every-point release preserved 665 modules and added 73, totalling 738. This release retains those 738 Lean modules and adds 361 modules for the algebra-of-jets alternative, for 1,099 mathematical and audit modules. The empty initial package-root scaffold is omitted; use the explicit imports and build targets in BUILD.md. All theorem statements and proof bodies are unchanged.

The endpoint is through every closed point of f(C) in the actual subbundle locus, over the original algebraically closed field, in characteristic zero or for the full tangent sheaf. Intrinsic tangency is tested on the rational image itself. The new proof constructs a finite covering curve, resolves the resulting ruled-surface family, follows special-fibre components and treats their full multiplicities in the tangency calculation.

See BUILD.md for the exact Lean toolchain, manifest pins, build targets and verification limits. Do not run `lake update`. This package does not import the Fano, del Pezzo or standalone Negativity projects.

The pinned frenzymath/MiyaokaMori-CharZero repository at 19bb10861c147ef393d002cdb03489130b653880 is a substantial dependency. It supplies punctured-cone and module geometry, normalisation, ruled surfaces, point blowups, special-fibre cycles, intersection theory and the component-chain argument. ConeInverse.lean adapts its punctured-cone inverse formulas; EveryPoint/CurveModel.lean adapts its normalisation construction. Their notices are retained. The upstream Apache-2.0 licence is included in LICENSES. Other upstream packages are fetched at their exact manifest revisions and retain their own licences. Publication is authorised; no new project-wide reuse licence is granted.

## Alternative proof: algebra of jets

The complex-field theorem `RationalCurves.JetAlgebra.bendAndBreak_jetAlgebra`
follows Paolo Cascini's separate algebra-of-jets manuscript. Import
`RationalCurves.JetAlgebra.GeometricEndpoint`; the independently expanded
statement is in `ExpandedEndpoint`, with checks in `ExpandedEndpointAudit`.
`MethodAudit` inspects the actual checked-body chain. `CombinedSupportAudit`
and the component audits print the transitive standard-only axiom inventories.

The proof constructs the actual graded jet algebra and its rank/degree series,
the high and radial ideals I,J and their radial quotient. Failure of nonradial
density gives generic nilpotence and a torsion-sensitive double filtration.
The convergent-series limit contradicts the harmonic choice of jet order.
The resulting actual polynomial parameter extends to P1; its actual integral
image is rational by Luroth, with original complex constants preserved.
Deleting the exceptional closed source image gives the required general open.
The older bend-and-break endpoint is not used to close this proof.

`TorsionLocalLengths` explicitly identifies rank-zero coherent degree with
the sum of finite local stalk lengths, including the zero-sheaf case. The
formula is supporting verification of the degree convention, not an additional
hypothesis. The frozen manuscript is `paper/bend-break-jet-algebra.tex`.
The twisted cone and harmonic sum follow the manuscript's attribution to
Dong, Gao, Guo, Sun, Wu and Xie, arXiv:2609.28465, §§2–4. The original
MiyaokaMori and Mathlib pins and attribution notices are preserved.
This alternative theorem has no tangency or every-point claim. Publication
does not grant a new project-wide reuse licence.
