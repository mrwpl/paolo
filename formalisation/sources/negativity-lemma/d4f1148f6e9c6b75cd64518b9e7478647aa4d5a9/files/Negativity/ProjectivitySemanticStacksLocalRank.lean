import Negativity.ProjectivitySemanticLocalTriviality
import StacksFrontier.AlgebraicGeometry.SheafRankOne.Basic
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleRankOne.Unconditional

/-! Transport the project's all-subopen rank-one trivializations to the
Stacks sectionwise trivialization interface. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

namespace Negativity

universe u


theorem locallyRankOne_exists_stacksTrivialization
    {Y : Scheme.{u}} (M : Y.Modules)
    (hM : IsLocallyRankOneModuleSheaf M) (y : Y) :
    ∃ U : Y.Opens, y ∈ U ∧
      Nonempty (Stacks.SheafDescent.Trivialization Y.presheaf M.val U) := by
  obtain ⟨U, hyU, e, he⟩ := hM y
  refine ⟨U, hyU, ⟨?_⟩⟩
  refine { θ := fun W h => (e W h.le).symm, θ_naturality := ?_ }
  intro W W' h h' m
  let eW := e W h.le
  let eW' := e W' (h'.le.trans h.le)
  apply eW'.injective
  have hn := he W' W h' h.le (eW.symm m)
  change eW' (eW'.symm (M.presheaf.map h'.op m)) =
    eW' (Y.presheaf.map h'.op (eW.symm m))
  rw [eW'.apply_symm_apply]
  change M.presheaf.map h'.op (eW (eW.symm m)) =
    eW' (Y.presheaf.map h'.op (eW.symm m)) at hn
  calc
    M.presheaf.map h'.op m =
        M.presheaf.map h'.op (eW (eW.symm m)) :=
      congrArg _ (eW.apply_symm_apply m).symm
    _ = eW' (Y.presheaf.map h'.op (eW.symm m)) := hn

/-- The project's natural local rank-one condition is strong enough to give
the Stacks invertible-module predicate on the same actual module sheaf. -/
theorem isInvertible_of_locallyRankOne
    {Y : Scheme.{u}} (M : Y.Modules)
    (hM : IsLocallyRankOneModuleSheaf M) :
    AlgebraicGeometry.SheafOfModules.IsInvertible
      Y.presheaf Y.ringCatSheaf.2 M := by
  classical
  choose U hyU t using fun y => locallyRankOne_exists_stacksTrivialization M hM y
  have hsup : (⨆ y, U y) = ⊤ := by
    apply eq_top_iff.mpr
    intro y _
    exact Opens.mem_iSup.mpr ⟨y, hyU y⟩
  have hcover : (Opens.grothendieckTopology Y).CoversTop U :=
    (Opens.coversTop_iff _ U).mpr (TopologicalSpace.IsOpenCover.mk hsup)
  have hloc : Stacks.SheafOfModules.Invertible.IsLocallyTrivial M :=
    Stacks.SheafRankOne.isLocallyTrivial_of_trivialization
      Y.presheaf Y.ringCatSheaf.2 M hcover (fun y => (t y).some)
  exact Stacks.SheafOfModules.isInvertible_of_isLocallyTrivial
    (𝒪 := Y.presheaf) (h𝒪 := Y.ringCatSheaf.2) M (h := hloc)

theorem CartierPresentation.associatedModuleSheaf_stacksIsInvertible
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D) :
    AlgebraicGeometry.SheafOfModules.IsInvertible
      Y.presheaf Y.ringCatSheaf.2 P.associatedModuleSheaf :=
  isInvertible_of_locallyRankOne P.associatedModuleSheaf
    P.associatedModuleSheaf_isLocallyRankOne

end Negativity
