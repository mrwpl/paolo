import Negativity.SurfaceExceptionalConnectedBoundary
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Irreducible

/-! In a connected Noetherian fiber, a nonempty proper closed support
meets an irreducible component whose generic locus is outside support.
The connectedness assumption is explicit; it remains to be established
for the actual proper birational fiber. -/

open Set TopologicalSpace

namespace Negativity

theorem exists_irreducibleComponent_crossing_closed_support
    {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    [NoetherianSpace T]
    (S : Set T) (hclosed : IsClosed S)
    (hne : S.Nonempty) (hproper : S ≠ univ) :
    ∃ Z : Set T, Z ∈ irreducibleComponents T ∧
      (Z ∩ S).Nonempty ∧ (Z ∩ Sᶜ).Nonempty := by
  let F : Set (Set T) :=
    {Z | Z ∈ irreducibleComponents T ∧ (Z ∩ Sᶜ).Nonempty}
  have hFfin : F.Finite :=
    NoetherianSpace.finite_irreducibleComponents.subset (by
      intro Z hZ
      exact hZ.1)
  have hFclosed : IsClosed (⋃₀ F) :=
    hFfin.isClosed_sUnion (fun Z hZ =>
      isClosed_of_mem_irreducibleComponents Z hZ.1)
  have hcover : Sᶜ ⊆ ⋃₀ F := by
    intro u hu
    let Z : Set T := irreducibleComponent u
    have huZ : u ∈ Z := mem_irreducibleComponent
    have hZF : Z ∈ F :=
      ⟨irreducibleComponent_mem_irreducibleComponents u,
        ⟨u, huZ, hu⟩⟩
    exact Set.mem_sUnion_of_mem huZ hZF
  have hclCover : closure Sᶜ ⊆ ⋃₀ F :=
    hFclosed.closure_subset_iff.mpr hcover
  obtain ⟨b, hbS, hbcl⟩ :=
    exists_support_frontier_point S hclosed hne hproper
  obtain ⟨Z, hZF, hbZ⟩ := hclCover hbcl
  exact ⟨Z, hZF.1, ⟨b, hbZ, hbS⟩, hZF.2⟩

end Negativity
