# Fano proof map

An interactive roadmap toward the 17 deformation families of smooth complex Fano threefolds of Picard number one. The map distinguishes verified results, partial results and open obligations. A verified box records its displayed theorem; it does not certify every downstream classification claim.

## Current snapshot — 30 November 2026

There are **129 boxes: 72 verified, 3 partial and 54 open**. All 27 Panel B model boxes remain verified. Five Panel G boxes are newly verified:

- The rank-one Fano index bound, including existence and boundedness of the conventional exact anticanonical divisibility index.
- Projective three-space: actual polarized model, invariants and nonempty existence.
- Primitive index-four recognition as polarized projective three-space.
- Smooth quadratic hypersurfaces in projective four-space: actual supplied-model invariants and nonempty existence.
- Primitive index-three recognition as a polarized smooth quadratic hypersurface.

Three accepted packages are exported through the main library. Their original algebraically closed characteristic-zero field and arbitrary Lean universe are retained. The canonical sheaf is the actual third relative differential sheaf, and the supplied polarizations are actual invertible sheaves.

The library build, 22 named and independently expanded package/component type checks, the normal axiom audit and a separate direct Lean replay passed. The three package axiom reports agree and contain only `propext`, `Classical.choice` and `Quot.sound`. The 233-module local source closure and all twelve dependency pins were checked. Twenty-two of the 23 accepted source files were integrated unchanged; one local instance helper was renamed to resolve an import-name collision. Its type, body and scope, the theorem bodies and the accepted statements are unchanged. The independent Linux comparison has not run; the normal and direct checks use the same Lean implementation.

Detailed verification records and source identities remain in the local project archive. This public site publishes the mathematical statements, theorem names, status summaries and public literature/book links, without internal research paths or private audit identifiers.

## Remaining work

The combined conventional-input aggregate interfaces, shared geometric infrastructure, index-one branch and deformation-family identification remain separate obligations. The index bound here has rank-one scope. The recognition results take a primitive ample polarization and an actual third- or fourth-root isomorphism as input. The verified model and recognition boxes do not establish connectedness or a deformation-family certificate.

## Using the map

Select a panel to view its proof structure. Search by title, mathematical statement or Lean declaration, and use the status filter to focus on verified or open results. Select a box to read its exact statement, hypotheses, conclusion, limitations and supporting results. Dependency highlighting shows how boxes fit together. The complete atlas contains all 129 boxes; the graph is a directed acyclic graph.

The site is static: `index.html`, `graph-data.js`, `app.js` and `styles.css`. Serve the directory with a local static HTTP server for preview. Node IDs, mathematical statements, hypotheses, conclusions, panel memberships, families, the 207 dependency edges and the book's existing page anchors are preserved in this update. The application code and styles are unchanged.
