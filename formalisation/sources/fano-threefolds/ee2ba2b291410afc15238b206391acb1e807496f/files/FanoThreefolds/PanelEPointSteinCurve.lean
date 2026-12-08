import FanoThreefolds.PanelEPointCentreSections
import StacksFrontier.AlgebraicGeometry.AmpleDegreeCriterion.CurveAmple
import StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.DualizingSheafRank
import StacksFrontier.AlgebraicGeometry.PicardGroup.Pullback

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.SheafOfModules.Invertible (tensorPower tensorPower_isInvertible)

universe u
namespace FanoThreefolds.PanelE

/-- Sectionlessness on a Stein source forces both a dualizing-degree inequality
on the curve and nonvanishing of first cohomology upstairs. -/
theorem steinCurve_dualizing_obstruction {k : Type u} [Field k] [IsAlgClosed k]
    {C Q : Scheme.{u}} [IsIntegral C] [IsGorenstein C] (p : C ⟶ Spec (.of k))
    [IsProper p] (d : topologicalKrullDim C = 1) (f : Q ⟶ C) [IsIso f.c]
    (L : C.Modules) [Stacks.Ample.IsInvertibleModule C L]
    (zero : Subsingleton Γ((Scheme.Modules.pullback f).obj L, ⊤)) :
    let W := Stacks.Duality.dualizingSheafOverField p
    letI := isInvertible_dualizingSheafOverField_of_connectedSpace k p d
    2 * invertibleCurveDegree k p d.le L ≤ invertibleCurveDegree k p d.le W ∧
      ¬ IsZero (Hgroup Q.ringCatSheaf ⊤ 1 ((Scheme.Modules.pullback f).obj W)) := by
  let W := Stacks.Duality.dualizingSheafOverField p
  letI := isInvertible_dualizingSheafOverField_of_connectedSpace k p d
  have below : Subsingleton Γ(L, ⊤) :=
    ⟨fun a b => (Scheme.Modules.bijective_pullbackGlobalSection_of_isIso_c f L).1
      (zero.elim _ _)⟩
  obtain ⟨degree, rank⟩ := dualizingDegree_of_subsingleton_sections p d L below
  refine ⟨degree, fun vanishes => ?_⟩
  letI := AddCommGrpCat.subsingleton_of_isZero vanishes
  letI : Subsingleton (Hgroup C.ringCatSheaf ⊤ 1 W) :=
    (lineH1EmbeddingOfStein f W).injective.subsingleton
  letI : Subsingleton (cohomologyOverField k p W 1) :=
    (cohomologyOverFieldAddEquivHgroup k p W 1).injective.subsingleton
  have hzero : Module.finrank k (cohomologyOverField k p W 1) = 0 :=
    Module.finrank_zero_of_subsingleton
  exact Nat.zero_ne_one (hzero.symm.trans rank)

/-- The cleared curve factor in the ample difference. Its two factors
are the actual integral tensor powers of the dualizing and restricted lines. -/
theorem sectionlessCurve_dualizingTwist_ample {k : Type u} [Field k] [IsAlgClosed k]
    {C : Scheme.{u}} (p : C ⟶ Spec (.of k)) [IsCurve k p] [IsProper p] [IsGorenstein C]
    (d : topologicalKrullDim C = 1) (L : C.Modules) [Stacks.Ample.IsInvertibleModule C L]
    (ample : Scheme.Modules.IsAmple C L) (zero : Subsingleton Γ(L, ⊤))
    (m n : ℤ) (hm : 0 < m) (hn : n < 2*m) :
    letI : IsIntegral C := (inferInstance : IsCurve k p).toIsIntegral
    let W := Stacks.Duality.dualizingSheafOverField p
    letI := isInvertible_dualizingSheafOverField_of_connectedSpace k p d
    let M := tensorPower C.presheaf C.ringCatSheaf.2 W m
    let N := tensorPower C.presheaf C.ringCatSheaf.2 L (-n)
    let hM := tensorPower_isInvertible C.presheaf C.ringCatSheaf.2 W m
    let hN := tensorPower_isInvertible C.presheaf C.ringCatSheaf.2 L (-n)
    letI := (Stacks.SheafOfModules.isInvertible_schemeTensor C M N
      ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 hM)
      ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 hN)).toAlgebraicGeometry
    Scheme.Modules.IsAmple C (Stacks.SheafOfModules.schemeTensor C M N) := by
  letI : IsIntegral C := (inferInstance : IsCurve k p).toIsIntegral
  let W := Stacks.Duality.dualizingSheafOverField p
  letI := isInvertible_dualizingSheafOverField_of_connectedSpace k p d
  let M := tensorPower C.presheaf C.ringCatSheaf.2 W m
  let N := tensorPower C.presheaf C.ringCatSheaf.2 L (-n)
  letI hM := tensorPower_isInvertible C.presheaf C.ringCatSheaf.2 W m
  letI hN := tensorPower_isInvertible C.presheaf C.ringCatSheaf.2 L (-n)
  letI := (Stacks.SheafOfModules.isInvertible_schemeTensor C M N
    ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 hM)
    ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 hN)).toAlgebraicGeometry
  change Scheme.Modules.IsAmple C (Stacks.SheafOfModules.schemeTensor C M N)
  apply (isAmple_iff_invertibleCurveDegree_pos k p d.le _).2
  have bound := (dualizingDegree_of_subsingleton_sections p d L zero).1
  have positive := (isAmple_iff_invertibleCurveDegree_pos k p d.le L).1 ample
  have add := invertibleCurveDegree_tensorSheaf_eq_add k p d.le M N
  change invertibleCurveDegree k p d.le (Stacks.SheafOfModules.schemeTensor C M N) =
    invertibleCurveDegree k p d.le M + invertibleCurveDegree k p d.le N at add
  rw [add]
  dsimp only [M, N]
  rw [invertibleCurveDegree_tensorPower k p d.le W m,
    invertibleCurveDegree_tensorPower k p d.le L (-n)]
  nlinarith [mul_le_mul_of_nonneg_left bound hm.le, mul_pos (sub_pos.mpr hn) positive]

end FanoThreefolds.PanelE
