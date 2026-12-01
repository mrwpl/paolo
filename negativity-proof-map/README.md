# Negativity Lemma: formalisation atlas

An interactive map of the proved projective birational Negativity Lemma, using the del Pezzo atlas interface and status colours.

Published page: https://paolocascini.net/negativity-proof-map/

## The theorem

Let f:Y→X be a projective birational morphism of normal varieties over an arbitrary field, and let D be a Q-Cartier rational Weil divisor. If −D is f-nef and f_*D is effective, then D is effective.

The unchanged human-approved proposition is Lean-proved. A conventional formulation using relative projective-bundle projectivity and Euler degree on actual closed integral residue-field fiber curves is also proved. The statements retain arbitrary fields, arbitrary Lean universes and arbitrary dimension.

## Panels

- A: the proved theorem and its principal proof ingredients.
- B: honest Cartier data, actual sheaf pullbacks, curve degree and relative nefness.
- C: birational coefficient reductions, principal boundaries and the nef contradiction.
- D: connected fibers and a genuine contracted support-crossing curve.
- E: conventional projectivity, signed Euler-degree comparison and the conventional corollary.
- F: optional comparisons and broader variants outside the completed target.

Choose a panel or the full atlas, search by statement or Lean name, and filter by status or source. Select a box for its hypotheses, conclusion, limitations and exact formal declarations. Highlight prerequisites or consequences, download the diagram as SVG, or download the public result data as JSON. Sidebar links connect the del Pezzo and Fano maps.

## Evidence and scope

The snapshot contains 34 curated milestones: 31 verified and 3 optional open extensions. Counts are not a percentage of mathematical effort.

For this map, the exact approved target and an independently written full signature of the conventional Euler-nef corollary passed fresh Lean checks. The displayed declaration names and their transitive axiom dependencies were also checked. Axiom lists contain only `propext`, `Classical.choice` and `Quot.sound`. The project records an earlier complete 697-module build; this update does not claim a new whole-project build. The Linux-sandbox SHEAF comparator remains unavailable on the macOS setup, so an independent checker run is not claimed.

The actual accepted geometry uses connected fibers via pinned Stein factorization and a two-point curve theorem. It does not assume an exceptional intersection matrix, resolution, Bertini, a surface reduction, or a closed center. Genuine associated invertible sheaves and positive-index scaling handle curves contained in divisor support.

The reverse comparison of projectivity definitions, a broader Euler comparison without the projective ample witness, and proper nonprojective variants remain separate. They are not missing premises of the proved projective theorem. The atlas does not claim every assertion of the full literature lemma.

Detailed sources, audit records, internal paths and private draft material remain in the local project archive. Public data contains scoped mathematical summaries, formal declaration names and upstream references.

The site is buildless HTML/CSS/JavaScript. Serve this directory with an ordinary static HTTP server for local preview. No paid service or external JavaScript package is needed. Keep stable node IDs, an acyclic dependency graph, explicit hypotheses, narrow statuses and content-hash asset suffixes when updating it.
