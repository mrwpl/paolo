import FanoThreefolds.NativeSpecialFamilyComparisonFamily
import FanoThreefolds.NativeSpecialFamilyComparisonBridge
import FanoThreefolds.APIGenusThreeDeformationUnit01
import FanoThreefolds.PanelEQuarticFamilyProof
import FanoThreefolds.ClaudeGenusEightExistenceUnit04
import StacksFrontier.AlgebraicGeometry.Curves.InseparableGenusChangeCurveDimension

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
open FanoThreefolds.PanelE.QuarticFamily
open FanoThreefolds.PanelE.API20261208 FanoThreefolds.PanelF.API20261208

universe u
namespace FanoThreefolds.PanelF.SpecialFamilyComparison
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k]

private theorem scalar_id (k : Type u) [Field k] : scalarStructure k k = 𝟙 _ := by
  rw [scalarStructure,← Spec.map_id,Spec.map_inj]
  ext a <;> rfl

/-- The marked fibre is the given source of the quartic embedding. -/
theorem quartic_mark (X : SchemeOverField k) (q : QuarticMember X.map) (sm : Smooth X.map) :
    Marked (coefficientStructure k) (universalProjection k) (fullSmoothParameterOpen k) X := by
  obtain ⟨j,F,closed,nz,ker,tri⟩ := q
  letI : IsClosedImmersion j := closed
  obtain ⟨a,ha⟩ := exists_nonzero_coefficient F nz
  obtain ⟨base,g,sq,_,_⟩ := prescribedPolynomialFiber k k F a ha
  obtain ⟨e,h⟩ := PanelE.presentation_of_kernel j _ ker
  let s := (quarticAuxiliaryIdeal F).subschemeι ≫ projToSpecCoeff k 4
  have comm : e.hom ≫ s = X.map := by
    dsimp only [s]
    rw [← Category.assoc,h,tri]
  have small : IsPullback e.hom X.map s (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨comm.trans (Category.comp_id _).symm⟩
  have big := small.paste_horiz sq
  rw [Category.id_comp] at big
  refine ⟨parameterPoint k k F a ha,base.trans (scalar_id k),?_,e.hom ≫ g,big⟩
  apply (parameter_mem_smooth_iff k F a ha).mpr
  have inv : e.inv ≫ X.map = s := e.inv_comp_eq.mpr comm.symm
  letI : Smooth X.map := sm
  exact (congrArg Smooth inv).mp (inferInstanceAs (Smooth (e.inv ≫ X.map)))

variable [IsAlgClosed k] [CharZero k]

/-- Every rational coefficient point specializes to a nonzero quartic. -/
theorem quartic_fibres (p : Spec (.of k) ⟶ coefficientProjectiveSpace k)
    (hp : p ≫ coefficientStructure k = 𝟙 _) :
    ∃ W : SchemeOverField k, Presented (universalProjection k) p W ∧
      (SmoothOfRelativeDimension 3 W.map → FanoMember W) := by
  have base := hp.trans (scalar_id k).symm
  obtain ⟨F,nz,eqn⟩ := everyFieldSpecialization k k p base
  let I := quarticAuxiliaryIdeal F
  let s := I.subschemeι ≫ projToSpecCoeff k 4
  obtain ⟨g,sq⟩ := PanelE.Claude20261209.GenusEight.Ring.closed_square (universalIdeal k)
    (ambientFiberMap k k p base) I eqn
  refine ⟨⟨I.subscheme,s⟩,⟨g,sq.paste_vert (ambientFiberMap_cartesian k k base)⟩,?_⟩
  intro sm
  letI : Smooth s := @SmoothOfRelativeDimension.smooth 3 _ _ s sm
  have q : QuarticMember s := ⟨I.subschemeι,F,inferInstance,nz,I.ker_subschemeι,rfl⟩
  obtain ⟨v,smooth,dim,volume⟩ := genusThreeMember_of_quartic s q
  exact ⟨v,smooth,dim,volume.1⟩

/-- The entire smooth quartic locus connects the two prescribed equations. -/
theorem compare_quartics (X Z : SchemeOverField k) (q : QuarticMember X.map) (sx : Smooth X.map)
    (r : QuarticMember Z.map) (sz : Smooth Z.map) : DeformationEquivalent X Z := by
  have mx := quartic_mark X q sx
  have mz := quartic_mark Z r sz
  letI : Nonempty (coefficientProjectiveSpace k) := by
    obtain ⟨p,_⟩ := mx
    exact ⟨p (IsLocalRing.closedPoint k)⟩
  letI : IrreducibleSpace (coefficientProjectiveSpace k) :=
    AlgebraicGeometry.irreducibleSpace_proj_of_isDomain (coefficientGrading k)
  letI : IsSeparated (coefficientStructure k) := by unfold coefficientStructure; infer_instance
  letI : QuasiCompact (coefficientStructure k) := by unfold coefficientStructure; infer_instance
  exact connect (smoothDimension_over_fullSmoothParameterOpen k)
    (fun p hp _ => quartic_fibres p hp) mx mz

theorem compare_three (X Z : SchemeOverField k) (hx : SuppliedThree X) (hz : SuppliedThree Z) :
    DeformationEquivalent X Z := by
  obtain ⟨W,q,sw,xw⟩ := toQuartic X hx
  obtain ⟨V,r,sv,zv⟩ := toQuartic Z hz
  have eqv := deformation_equivalence (k := k)
  exact eqv.trans xw (eqv.trans (compare_quartics W V q sw r sv) (eqv.symm zv))

end FanoThreefolds.PanelF.SpecialFamilyComparison
