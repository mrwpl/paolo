import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.DualizingDegree
import StacksFrontier.AlgebraicGeometry.Curves.GenusZeroPositiveDegree.ProjectiveLineCharacterization
import StacksFrontier.AlgebraicGeometry.Curves.LargeDegreeVanishing
import StacksFrontier.AlgebraicGeometry.AmpleDegreeCriterion.CohomologyBridge
import StacksFrontier.AlgebraicGeometry.InvertiblePushforwardPullback
import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.LerayFirstCohomologyExactness

open AlgebraicGeometry CategoryTheory Stacks.Cohomology.LerayLowDegree

universe u

namespace FanoThreefolds.PanelE

attribute [local instance] abelianSheafHasSheafify

/-- A line with zero actual sections on a proper integral Gorenstein curve forces
the dualizing degree to be at least twice its degree. The first cohomology
of the same dualizing sheaf has dimension one. -/
theorem dualizingDegree_of_subsingleton_sections
    {k : Type u} [Field k] [IsAlgClosed k] {C : Scheme.{u}} [IsIntegral C]
    (p : C ⟶ Spec (.of k)) [IsProper p] [IsGorenstein C]
    (dim : topologicalKrullDim C = 1) (L : C.Modules)
    [SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 L]
    (zero : Subsingleton Γ(L, ⊤)) :
    letI := isInvertible_dualizingSheafOverField_of_connectedSpace k p dim
    2 * invertibleCurveDegree k p dim.le L ≤
        invertibleCurveDegree k p dim.le (Stacks.Duality.dualizingSheafOverField p) ∧
      Module.finrank k (cohomologyOverField k p (Stacks.Duality.dualizingSheafOverField p) 1) = 1 := by
  letI := isInvertible_dualizingSheafOverField_of_connectedSpace k p dim
  letI : IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop) :=
    isIso_globalSections_of_finrank_eq_one p (finrank_globalSections_eq_one k p)
  letI : Subsingleton (cohomologyOverField k p L 0) :=
    ⟨fun x y => (cohomologyOverFieldZeroEquivSections k p L).injective (zero.elim _ _)⟩
  have rr := finrank_sub_finrank_eq_invertibleCurveDegree_add_genus k p dim.le L
  rw [Module.finrank_zero_of_subsingleton] at rr
  refine ⟨?_, finrank_cohomologyOverField_one_dualizingSheafOverField_of_isInvertible k p dim.le⟩
  rw [invertibleCurveDegree_dualizingSheafOverField_of_isInvertible k p dim.le]
  omega

/-- Along a morphism with `O_C ≅ f_*O_Q`, pullback of an invertible sheaf
retains its first cohomology through the injective first Leray edge. -/
noncomputable def lineH1EmbeddingOfStein {Q C : Scheme.{u}} (f : Q ⟶ C)
    [IsIso f.c] (L : C.Modules) [Stacks.Ample.IsInvertibleModule C L] :
    (Hgroup C.ringCatSheaf ⊤ 1 L : Type u) ↪
      (Hgroup Q.ringCatSheaf ⊤ 1 ((Scheme.Modules.pullback f).obj L) : Type u) := by
  let N := (Scheme.Modules.pullback f).obj L
  let G := (SheafOfModules.toSheaf Q.ringCatSheaf).obj N
  letI := Scheme.Modules.isIso_unit_app_of_isIso_c f L
  let unitIso := asIso ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app L)
  let pushIso : (SheafOfModules.toSheaf C.ringCatSheaf).obj L ≅
      (abelianPushforward.{u,u} f.base).obj G :=
    (SheafOfModules.toSheaf C.ringCatSheaf).mapIso unitIso ≪≫
      (Stacks.Cohomology.ModulePushforwardComparison.modulePushforwardCompToSheafIso
        f.toLRSHom.toShHom).app N
  let before := ((Stacks.Cohomology.ModuleComparison.rightDerivedEvaluationForgetIso
    C.ringCatSheaf ⊤ 1).app L).symm ≪≫
    (Stacks.Cohomology.ModuleComparison.rightDerivedSectionsForgetIso C.ringCatSheaf ⊤ 1).app L ≪≫
    (abelianCohomology.{u,u} C.toTopCat ⊤ 1).mapIso pushIso
  let after := ((Stacks.Cohomology.ModuleComparison.rightDerivedSectionsForgetIso
    Q.ringCatSheaf ⊤ 1).app N).symm ≪≫
    (Stacks.Cohomology.ModuleComparison.rightDerivedEvaluationForgetIso Q.ringCatSheaf ⊤ 1).app N
  let edge : ((abelianCohomology.{u,u} C.toTopCat ⊤ 1).obj
      ((abelianPushforward.{u,u} f.base).obj G) : Type u) ↪
      ((abelianCohomology.{u,u} Q.toTopCat ⊤ 1).obj G : Type u) :=
    ⟨(abelianEdgeMap.{u,u} f.base 1).app G, abelianEdgeMap_injective.{u,u} f.base G⟩
  exact (before.addCommGroupIsoToAddEquiv.toEquiv.toEmbedding.trans edge).trans
    after.addCommGroupIsoToAddEquiv.toEquiv.toEmbedding

end FanoThreefolds.PanelE
