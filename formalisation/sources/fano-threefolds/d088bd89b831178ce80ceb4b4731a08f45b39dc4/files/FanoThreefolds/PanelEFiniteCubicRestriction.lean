import FanoThreefolds.PanelEGenus
import FanoThreefolds.PanelBSectionHilbertSeries
import StacksFrontier.AlgebraicGeometry.AffineMorphismEuler.Basic
import StacksFrontier.AlgebraicGeometry.AffineQcohPushforward.Basic
import StacksFrontier.AlgebraicGeometry.FiniteDirectImageCoherent.Basic
import StacksFrontier.AlgebraicGeometry.Variety.Projective.RegularityGlobalGenerationUnconditional
import StacksFrontier.AlgebraicGeometry.QuasicoherentBasicOpen.LocalSections
import FanoThreefolds.PanelBDegreeFiveCoordinateRing
import StacksFrontier.AlgebraicGeometry.ProjectionFormulaMap.Consequence
import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.ComparisonNatural

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.Ample (tensorPowModule)
open Stacks.AmpleProjectiveImmersion (projectiveSpaceTwistingSheaf)
open Stacks.AlgebraicGeometry.ProjTwistFunctor (projectiveTwistFunctor)

universe u

namespace FanoThreefolds.PanelE

/-- An affine map to projective space is a closed immersion when its direct image of the
structure sheaf is regular at `m` and its structure map is onto on sections of that one twist. -/
theorem isClosedImmersion_of_regular_of_singleTwist_surjective
    {k : Type u} [Field k] {X : Scheme.{u}} (r : ℕ)
    (j : X ⟶ projectiveSpaceOverRing r (.of k)) [IsAffineHom j] (m : ℤ) :
    let F := (Scheme.Modules.pushforward j).obj (_root_.SheafOfModules.unit X.ringCatSheaf)
    let φ := _root_.SheafOfModules.unitToPushforwardObjUnit j.toRingCatSheafHom
    ∀ coh : F.IsCoherent, @IsMRegular k _ r F coh m →
      Function.Surjective (Scheme.Modules.Hom.app ((projectiveTwistFunctor r m).map φ) ⊤) →
      IsClosedImmersion j := by
  intro F φ coh reg onto
  letI : F.IsCoherent := coh
  let T := projectiveTwistFunctor (R := k) r m
  have gen := isGeneratedByGlobalSections_projectiveTwist_of_isMRegular_field k r F m reg
  have hmap : Epi (T.map φ) := epi_of_isGeneratedByGlobalSections_of_surjective
    (T.map φ) gen (surjective_sectionsMap_of_surjective_app_top (T.map φ) onto)
  have hep : Epi φ := epi_of_epi_projectiveTwistFunctor_map r m φ hmap
  letI : F.IsQuasicoherent := isQuasicoherent_of_isCoherent F
  letI : (_root_.SheafOfModules.unit (projectiveSpaceOverRing r (.of k)).ringCatSheaf).IsQuasicoherent :=
    Stacks.AlgebraicGeometry.AffineQcohPushforward.isQuasicoherent_unit _
  exact isClosedImmersion_iff_isAffineHom.mpr ⟨inferInstance, fun U hU =>
    @surjective_app_of_epi_of_isAffineOpen (projectiveSpaceOverRing r (.of k))
      (_root_.SheafOfModules.unit (projectiveSpaceOverRing r (.of k)).ringCatSheaf) F
      inferInstance inferInstance φ hep U hU⟩

/-- Three-regularity for the actual direct image along any finite polarized anticanonical map.
No immersion, condition on the degree, or hypothesis on its scheme-theoretic image is used. -/
theorem anticanonical_finitePushforward_threeRegular {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    (ample : Scheme.Modules.IsAmple X A) (anti : A ≅ sheafDual (canonicalBundle s))
    (r : ℕ) (j : X ⟶ projectiveSpaceOverRing r (.of k)) [IsFinite j]
    (triangle : j ≫ projectiveSpaceToBase k r = s)
    (polar : (Scheme.Modules.pullback j).obj (projectiveSpaceTwistingSheaf r (Spec (.of k))) ≅ A) :
    let F := (Scheme.Modules.pushforward j).obj (_root_.SheafOfModules.unit X.ringCatSheaf)
    ∃ coh : F.IsCoherent, @IsMRegular k _ r F coh 3 := by
  intro F
  let OX := _root_.SheafOfModules.unit X.ringCatSheaf
  letI : OX.IsCoherent := Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k s
  letI : IsLocallyNoetherian (projectiveSpaceOverRing r (.of k)) :=
    projectiveSpaceOver_isLocallyNoetherian r (Spec (.of k))
  letI : F.IsCoherent := Stacks.AlgebraicGeometry.FiniteDirectImageCoherent.isCoherent_pushforward_of_isFinite j OX
  refine ⟨inferInstance, fun q hq _ => ?_⟩
  let P := tensorPowModule X A
  let n : ℤ := 3 - (q : ℤ)
  let p := projectiveSpaceToBase k r
  letI : Stacks.Ample.IsInvertibleModule X (P n) := Stacks.Ample.isInvertibleModule_tensorPowModule X A n
  letI : (P n).IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k s (P n)
  letI : (P n).IsQuasicoherent := isQuasicoherent_of_isCoherent (P n)
  have van : Subsingleton (cohomologyOverField k s (P n) q) := by
    by_cases h : q ≤ 3
    · have e : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (by dsimp only [n]; omega)
      simpa only [e] using anticanonicalPowerHigherVanishing s hd A anti ample n.toNat q hq
    · exact ModuleCat.subsingleton_of_isZero (isZero_cohomologyOverField_of_topologicalKrullDim_le'
        k s (P n) hd.le (show 3 < q by omega))
  have source : Subsingleton (cohomologyOverField k (j ≫ p) (P n) q) := by
    change Subsingleton (cohomologyOverField k (j ≫ projectiveSpaceToBase k r) (P n) q)
    rw [triangle]
    exact van
  let cmp := cohomologyOverFieldIso k p (PanelB.polarizedPushforwardTwistIso r j A polar n) q ≪≫
    (cohomologyOverFieldPushforwardIsoOfIsAffineHom k j p (P n) q).symm
  exact (isZero_cohomologyOverField_iff_isZero_hgroup k p (projectiveTwist r F n) q).1
    (ModuleCat.isZero_iff_subsingleton.mpr (cmp.toLinearEquiv.toEquiv.subsingleton_congr.mpr source))

/-- For the finite map, only the cubic restriction must be tested. Its source is the actual
twisted ambient structure sheaf and its target is the actual twisted pushforward. -/
theorem anticanonical_isClosedImmersion_of_cubicRestriction_surjective {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
    [IsProjectiveVariety k s] [Smooth s] (hd : topologicalKrullDim X = 3)
    (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A] (ample : Scheme.Modules.IsAmple X A)
    (anti : A ≅ sheafDual (canonicalBundle s)) (r : ℕ)
    (j : X ⟶ projectiveSpaceOverRing r (.of k)) [IsFinite j]
    (triangle : j ≫ projectiveSpaceToBase k r = s)
    (polar : (Scheme.Modules.pullback j).obj (projectiveSpaceTwistingSheaf r (Spec (.of k))) ≅ A)
    (cubics : Function.Surjective (Scheme.Modules.Hom.app ((projectiveTwistFunctor r 3).map
      (_root_.SheafOfModules.unitToPushforwardObjUnit j.toRingCatSheafHom)) ⊤)) : IsClosedImmersion j := by
  obtain ⟨coh, reg⟩ := anticanonical_finitePushforward_threeRegular s hd A ample anti r j triangle polar
  exact isClosedImmersion_of_regular_of_singleTwist_surjective r j 3 coh reg cubics

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open Stacks.AlgebraicGeometry.ProjTwistFunctor (projectiveTwistFunctor)
open Stacks.AlgebraicGeometry.ProjTwistTensorPow (twistOver)
open Stacks.ProjectionFormula

universe u

namespace FanoThreefolds.PanelE

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- For every ambient twist, surjectivity of the twisted structure map on sections is exactly
surjectivity of ordinary pullback of sections. This uses the projection formula at the unit. -/
theorem projectiveTwistedStructure_surjective_iff_pullback {k : Type u} [Field k]
    {X : Scheme.{u}} (r : ℕ) (j : X ⟶ projectiveSpaceOverRing r (.of k)) (d : ℤ) :
    Function.Surjective (Scheme.Modules.Hom.app ((projectiveTwistFunctor r d).map
      (_root_.SheafOfModules.unitToPushforwardObjUnit j.toRingCatSheafHom)) ⊤) ↔
    Function.Surjective (pullbackSectionTop j (twistOver r (Spec (.of k)) d)) := by
  let Y := projectiveSpaceOverRing r (.of k)
  let L : Y.Modules := twistOver r (Spec (.of k)) d
  let f := j.toLRSHom.toShHom
  let O := _root_.SheafOfModules.unit X.ringCatSheaf
  let v := _root_.SheafOfModules.unitToPushforwardObjUnit j.toRingCatSheafHom
  let E := _root_.SheafOfModules.evaluation Y.ringCatSheaf (op (⊤ : Y.Opens))
  let P : MorphismProperty Y.Modules := (MorphismProperty.epimorphisms _).inverseImage E
  let η := (Scheme.Modules.pullbackPushforwardAdjunction j).unit
  let T := tensorRightInvertible Y L
  let B := T.obj (_root_.SheafOfModules.unit Y.ringCatSheaf)
  let e : B ≅ L := unitTensorIso Y.toRingedSpace L
  let b := (Scheme.Modules.pushforward j).map (structureComparison f L)
  let π := projectionFormulaMap' f O L
  letI : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L :=
    Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _
      (Stacks.AlgebraicGeometry.ProjTwistTensorPow.isInvertibleModule_twistOver r (Spec (.of k)) d)
  letI : Stacks.SheafOfModules.IsInvertible Y.toRingedSpace.sheaf.obj
      (Stacks.RingedSpace.structureRingSheaf Y.toRingedSpace).property L :=
    isInvertible_structureRingSheaf L
  letI : IsIso π := isIso_projectionFormulaMap f O L
  letI : IsIso (structureComparison f L) := isIso_structureComparison f L
  letI : IsIso b := (Scheme.Modules.pushforward j).map_isIso _
  have triangle : T.map v ≫ π = η.app B ≫ b :=
    tensorUnitToPushforward_comp_projectionFormulaMap' f L
  have changeTwist : T.map v = (projectiveTwistFunctor (R := k) r d).map v := by
    have h := (Functor.tensorRightOfUncurryIso
      (Stacks.SheafOfModules.Tensor.sheafTensor ⟨Y.toRingedSpace.presheaf, Y.toRingedSpace.IsSheaf⟩) L).hom.naturality v
    change T.map v ≫ 𝟙 _ = 𝟙 _ ≫ (projectiveTwistFunctor (R := k) r d).map v at h
    simpa only [Category.comp_id, Category.id_comp] using h
  have equiv : P ((projectiveTwistFunctor (R := k) r d).map v) ↔ P (η.app L) := by
    rw [← changeTwist, ← P.cancel_right_of_respectsIso (T.map v) π, triangle,
      P.cancel_right_of_respectsIso (η.app B) b,
      ← P.cancel_right_of_respectsIso (η.app B) ((Scheme.Modules.pullback j ⋙ Scheme.Modules.pushforward j).map e.hom),
      ← η.naturality e.hom]
    exact P.cancel_left_of_respectsIso e.hom (η.app L)
  exact ((ModuleCat.epi_iff_surjective (E.map _)).symm.trans equiv).trans
    (ModuleCat.epi_iff_surjective (E.map (η.app L)))

/-- A finite polarized anticanonical map to the polynomial Proj is a closed immersion when
the actual homogeneous cubics restrict onto all sections of its third twist. -/
theorem polynomialAnticanonical_isClosedImmersion_of_cubics {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
    [IsProjectiveVariety k s] [Smooth s] (hd : topologicalKrullDim X = 3)
    (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A] (ample : Scheme.Modules.IsAmple X A)
    (anti : A ≅ sheafDual (canonicalBundle s)) (r : ℕ)
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k r)) [IsFinite j]
    (triangle : j ≫ projToSpecCoeff k r = s)
    (polar : (Scheme.Modules.pullback j).obj (twistingSheaf (polyGrading k r) 1) ≅ A)
    (cubics : Function.Surjective (fun F : polyGrading k r 3 =>
      pullbackSectionTop j (twistingSheaf (polyGrading k r) 3) (degreeSection (polyGrading k r) 3 F))) :
    IsClosedImmersion j := by
  let m := Stacks.ProjectiveCohomology.projModelIso k r
  let g := j ≫ m.hom
  let Q := twistOver r (Spec (.of k))
  let cmp (d : ℤ) : (Scheme.Modules.pullback m.hom).obj (Q d) ≅ twistingSheaf (polyGrading k r) d :=
    Stacks.ProjectiveCohomology.pullbackProjModelIsoHomTwistOverIso k r d
  have tri : g ≫ projectiveSpaceToBase k r = s := by
    have hm : m.hom ≫ projectiveSpaceToBase k r = projToSpecCoeff k r :=
      (Stacks.ProjectiveCohomology.projModelIso_hom_structureMorphism k r).trans
        (Stacks.ProjectiveCohomology.projToSpecCoeff_eq_projModelToSpec k r).symm
    exact (Category.assoc _ _ _).trans ((congrArg (j ≫ ·) hm).trans triangle)
  let pol := (Scheme.Modules.pullbackComp j m.hom).symm.app (Q 1) ≪≫
    (Scheme.Modules.pullback j).mapIso (cmp 1) ≪≫ polar
  have atCubics : Function.Surjective (pullbackSectionTop j (twistingSheaf (polyGrading k r) 3)) :=
    fun y => by obtain ⟨F,hF⟩ := cubics y; exact ⟨_,hF⟩
  have atModel := PanelB.degreeFiveRestrictionSurjectiveOfIso j (cmp 3).symm atCubics
  let u := (Scheme.Modules.pullbackPushforwardAdjunction m.hom).unit.app (Q 3)
  letI : IsIso u := Stacks.AlgebraicGeometry.RelativeProjChain.isIso_pullbackPushforwardAdjunction_unit_app m.hom (Q 3)
  have alongIso : Function.Surjective (pullbackSectionTop m.hom (Q 3)) :=
    fun y => ⟨(asIso u).inv.app ⊤ y, Scheme.Modules.app_inv_app (asIso u).symm ⊤ y⟩
  have res : Function.Surjective (pullbackSectionTop g (Q 3)) := by
    let e := (Scheme.Modules.pullbackComp j m.hom).app (Q 3)
    intro y
    obtain ⟨a,ha⟩ := (atModel.comp alongIso) (e.inv.app ⊤ y)
    exact ⟨a, Scheme.Modules.inv_app_injective e (op ⊤) ((pullbackSectionTop_comp j m.hom (Q 3) a).trans ha)⟩
  letI : IsFinite g := inferInstanceAs (IsFinite (j ≫ m.hom))
  have cl : IsClosedImmersion g := anticanonical_isClosedImmersion_of_cubicRestriction_surjective
    s hd A ample anti r g tri pol ((projectiveTwistedStructure_surjective_iff_pullback r g 3).2 res)
  exact (MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion) j m.hom).1 cl

end FanoThreefolds.PanelE

end
