# Directed bend and break via directed jets

This source release formalises Paolo Cascini's version-13 proof, including the stronger every-point revision.

The main theorem is `RationalCurves.directed_bend_and_break_every_regular_point`. Import `RationalCurves.EveryPoint.Main`. Its named and independently expanded statement checks are in `RationalCurves.EveryPoint.MainAudit`; `RationalCurves.EveryPoint.MethodAudit` inspects the proof-reference graph.

The earlier general-point theorem is retained as `RationalCurves.directed_bend_and_break`, with import `RationalCurves.DirectedBendAndBreak`. The release preserves all 665 earlier modules and adds 73 new modules, totalling 738 mathematical and audit modules. The empty initial package-root scaffold is omitted; use the explicit imports and build targets in BUILD.md. All theorem statements and proof bodies are unchanged.

The endpoint is through every closed point of f(C) in the actual subbundle locus, over the original algebraically closed field, in characteristic zero or for the full tangent sheaf. Intrinsic tangency is tested on the rational image itself. The new proof constructs a finite covering curve, resolves the resulting ruled-surface family, follows special-fibre components and treats their full multiplicities in the tangency calculation.

See BUILD.md for the exact Lean toolchain, manifest pins, build targets and verification limits. Do not run `lake update`. This package does not import the Fano, del Pezzo or standalone Negativity projects.

The pinned frenzymath/MiyaokaMori-CharZero repository at 19bb10861c147ef393d002cdb03489130b653880 is a substantial dependency. It supplies punctured-cone and module geometry, normalisation, ruled surfaces, point blowups, special-fibre cycles, intersection theory and the component-chain argument. ConeInverse.lean adapts its punctured-cone inverse formulas; EveryPoint/CurveModel.lean adapts its normalisation construction. Their notices are retained. The upstream Apache-2.0 licence is included in LICENSES. Other upstream packages are fetched at their exact manifest revisions and retain their own licences. Publication is authorised; no new project-wide reuse licence is granted.
