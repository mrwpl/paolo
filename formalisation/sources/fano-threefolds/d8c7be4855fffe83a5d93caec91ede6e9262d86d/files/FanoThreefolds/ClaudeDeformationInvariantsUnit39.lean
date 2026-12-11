import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Irreducible

/-!
# Unit 39: topological bookkeeping for the curve route

Pure topology.  Let `pt : ι → X` be a family of points (in the application: the rational points of
the base of a family) and `le` a transitive relation on `ι` (in the application: "the invariants at
the first point are dominated by those at the second").

* `le_of_mem_component₃₉`: if every point `p` dominates (`le p y`) the points `y` of some open set
  meeting each irreducible component through `p` (the *extension* step), if `le` holds between any
  two points on a "curve" (the *curve* step), and if from every point `q` of a component one can
  reach any open set meeting that component along a curve (the *moving* step), then `le p q` holds
  for any two points `p, q` of a common irreducible component.
* `exists_open_forall_mem_component₃₉`: on a Noetherian space every point `x` has an open
  neighbourhood all of whose points share an irreducible component with `x`.
* `exists_open_iff_of_component₃₉`: hence a property which propagates inside irreducible
  components is locally constant (the input of `rational_iff_of_locallyConstant`, Unit 11).
-/

namespace FanoThreefolds.PanelF.Claude20261208

open TopologicalSpace

/-- **Component step of the curve route.** -/
theorem le_of_mem_component₃₉ {X ι : Type*} [TopologicalSpace X] (pt : ι → X)
    (le : ι → ι → Prop) (htrans : ∀ a b c, le a b → le b c → le a c)
    (Curve : Set X → Prop)
    (ext : ∀ p, ∀ Z ∈ irreducibleComponents X, pt p ∈ Z →
      ∃ U : Set X, IsOpen U ∧ (U ∩ Z).Nonempty ∧ ∀ y, pt y ∈ U → pt y ∈ Z → le p y)
    (curve : ∀ C, Curve C → ∀ x y, pt x ∈ C → pt y ∈ C → le y x)
    (move : ∀ q, ∀ Z ∈ irreducibleComponents X, pt q ∈ Z → ∀ U : Set X, IsOpen U →
      (U ∩ Z).Nonempty → pt q ∉ U →
      ∃ C, Curve C ∧ pt q ∈ C ∧ ∃ y, pt y ∈ U ∧ pt y ∈ Z ∧ pt y ∈ C) :
    ∀ p q, ∀ Z ∈ irreducibleComponents X, pt p ∈ Z → pt q ∈ Z → le p q := by
  intro p q Z hZ hp hq
  obtain ⟨U, hU, hUZ, hle⟩ := ext p Z hZ hp
  by_cases hqU : pt q ∈ U
  · exact hle q hqU hq
  · obtain ⟨C, hC, hqC, y, hyU, hyZ, hyC⟩ := move q Z hZ hq U hU hUZ hqU
    exact htrans _ _ _ (hle y hyU hyZ) (curve C hC q y hqC hyC)

/-- On a Noetherian space every point has an open neighbourhood whose points all lie on an
irreducible component through the given point. -/
theorem exists_open_forall_mem_component₃₉ {X : Type*} [TopologicalSpace X] [NoetherianSpace X]
    (x : X) : ∃ W : Set X, IsOpen W ∧ x ∈ W ∧
      ∀ y ∈ W, ∃ Z ∈ irreducibleComponents X, x ∈ Z ∧ y ∈ Z := by
  classical
  let F : Set (Set X) := {Z | Z ∈ irreducibleComponents X ∧ x ∉ Z}
  have hF : F.Finite :=
    (NoetherianSpace.finite_irreducibleComponents (α := X)).subset (fun Z hZ => hZ.1)
  have hclosed : IsClosed (⋃ Z ∈ F, Z) :=
    hF.isClosed_biUnion (fun Z hZ => isClosed_of_mem_irreducibleComponents Z hZ.1)
  refine ⟨(⋃ Z ∈ F, Z)ᶜ, hclosed.isOpen_compl, ?_, ?_⟩
  · simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    intro Z hZ hxZ
    exact hZ.2 hxZ
  · intro y hy
    obtain ⟨Z, hZ, hyZ⟩ :=
      exists_mem_irreducibleComponents_subset_of_isIrreducible {y} isIrreducible_singleton
    refine ⟨Z, hZ, ?_, hyZ rfl⟩
    by_contra hxZ
    apply hy
    exact Set.mem_biUnion (show Z ∈ F from ⟨hZ, hxZ⟩) (hyZ rfl)

/-- A property propagating inside irreducible components is locally constant on a Noetherian
space. -/
theorem exists_open_iff_of_component₃₉ {X ι : Type*} [TopologicalSpace X] [NoetherianSpace X]
    (pt : ι → X) (P : ι → Prop)
    (h : ∀ p q, ∀ Z ∈ irreducibleComponents X, pt p ∈ Z → pt q ∈ Z → P p → P q) (p : ι) :
    ∃ W : Set X, IsOpen W ∧ pt p ∈ W ∧ ∀ q, pt q ∈ W → (P q ↔ P p) := by
  obtain ⟨W, hW, hpW, hcomp⟩ := exists_open_forall_mem_component₃₉ (pt p)
  refine ⟨W, hW, hpW, fun q hq => ?_⟩
  obtain ⟨Z, hZ, hpZ, hqZ⟩ := hcomp (pt q) hq
  exact ⟨h q p Z hZ hqZ hpZ, h p q Z hZ hpZ hqZ⟩

end FanoThreefolds.PanelF.Claude20261208
