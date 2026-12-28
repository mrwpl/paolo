# Directed bend and break via directed jets

This source release formalises the version-13 directed-jet proof supplied by Paolo Cascini.

The main theorem is `RationalCurves.directed_bend_and_break`. Import `RationalCurves.DirectedBendAndBreak`. The expanded endpoint is in `RationalCurves.DirectedBendAndBreakAudit`; `RationalCurves.ProofRouteAudit` inspects the method-reference graph.

The release contains 665 checked mathematical and audit modules. The private initial empty package-root scaffold is omitted; use the named import above. No theorem statement or proof body has been changed for publication.

See BUILD.md for the exact toolchain, pinned dependencies, explicit build targets and verification limits. Do not run `lake update`. The release is independent of the Fano, del Pezzo and standalone Negativity packages.

ConeInverse.lean adapts elementary punctured-cone inverse formulas from frenzymath/MiyaokaMori-CharZero at revision 19bb10861c147ef393d002cdb03489130b653880. Its source attribution and modification notice are retained. The upstream Apache-2.0 licence is included in LICENSES. Other upstream packages are fetched at their exact manifests and retain their own licences. Publication is authorised; no new project-wide reuse licence is granted.
