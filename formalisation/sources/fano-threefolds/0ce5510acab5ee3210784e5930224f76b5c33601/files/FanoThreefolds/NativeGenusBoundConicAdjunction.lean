import FanoThreefolds.NativeGenusBoundCanonicalPair
import FanoThreefolds.NativeGenusBoundSectionCost
import FanoThreefolds.PanelEPointFiniteBase
import StacksFrontier.AlgebraicGeometry.Different.TheDifferent.SmoothFormula

/-! Mixed Cartier adjunction on a smooth threefold. We use the normalized
Cartier calculation from GenerationSectionCurves at two different divisors.
The second cuts the anticanonical system on the first. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits RingedSpaceModuleAdjunction
open MonoidalCategory Opposite Stacks.Duality
open Stacks.Divisors (IsEffectiveCartierDivisor divisorSheaf picardClass)
open Stacks.Picard (schemePullbackClassHom)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Conic
open Flag

attribute [local instance] recognitionDivisorInvertible

@[instance_reducible] noncomputable local instance mixedCutMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

private noncomputable abbrev mixedNormalTensor {W : Scheme.{u}} (D : W.IdealSheafData)
    (G : W.Modules) : D.subscheme.Modules :=
  ((Scheme.Modules.pullback D.subschemeι).obj (Stacks.Divisors.divisorSheaf D)) ⊗
    ((Scheme.Modules.pullback D.subschemeι).obj G)

section StandardModel

attribute [local instance 10000] HasDerivedCategory.standard

set_option maxHeartbeats 900000 in
/-- Resolve the Cartier quotient, tensor by the flat bundle, and descend the
resulting single-degree complex along the fully faithful direct image. -/
private noncomputable def mixedCartierSingle {W : Scheme.{u}} (D : W.IdealSheafData)
    [Stacks.Divisors.IsEffectiveCartierDivisor D] (G : W.Modules)
    [Stacks.Ample.IsInvertibleModule W G] :
    (Stacks.Divisors.closedQuotient D).derivedSheafHomExactSupport.obj
      ((DerivedCategory.singleFunctor W.Modules 0).obj G) ≅
        (DerivedCategory.singleFunctor D.subscheme.Modules 1).obj (mixedNormalTensor D G) := by
  let Q := Stacks.Divisors.closedQuotient D
  let T := Stacks.SheafOfModules.canonicalDerivedTensorProduct
    (Stacks.SheafOfModules.ringedSite W.sheaf)
  let N := (Stacks.Divisors.normalShortComplex D).X₃
  have hG := Stacks.SheafOfModules.KFlatResolution.kFlat_single_of_isFlat
    (Stacks.SheafOfModules.ringedSite W.sheaf).O G
    (Stacks.SheafOfModules.isFlat_of_isInvertible (X := W.toRingedSpace) G
      ‹Stacks.Ample.IsInvertibleModule W G›) 0
  letI := T.commShift_right ((DerivedCategory.singleFunctor _ 0).obj G)
  let unshift := ((DerivedCategory.singleFunctors W.Modules).shiftIso (-1) 1 0 (by decide)).app N
  refine (modulePushforward Q.i).isoSingleOfFullyFaithful _ _ 1
    (Stacks.Divisors.pushforwardDerivedSheafHomExactSupportTensorIso D _ ≪≫
      (T.tensor.obj ((DerivedCategory.singleFunctor _ 0).obj G)).mapIso unshift.symm ≪≫
      ((T.tensor.obj ((DerivedCategory.singleFunctor _ 0).obj G)).commShiftIso (-1 : ℤ)).app _ ≪≫
      (shiftFunctor _ (-1 : ℤ)).mapIso (T.tensorSingleIso G N hG) ≪≫
      ((DerivedCategory.singleFunctors W.Modules).shiftIso (-1) 1 0 (by decide)).app _ ≪≫
      (DerivedCategory.singleFunctor W.Modules 1).mapIso (Stacks.Divisors.nonempty_tensor_pushforward_iso D G).some)

end StandardModel

attribute [local instance] ModuleCat.hasDerivedCategory _root_.SheafOfModules.hasDerivedCategory
  AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

private local instance mixedCutQuasiSeparated {W V : Scheme.{u}} (s : W ⟶ V)
    [IsProper s] (D : W.IdealSheafData) : QuasiSeparated (D.subschemeι ≫ s) := by
  have mono {A B : Scheme.{u}} (i : A ⟶ B) [IsClosedImmersion i] : Mono i := inferInstance
  letI := mono D.subschemeι
  letI sep : IsSeparated s := ‹IsProper s›.toIsSeparated
  exact @quasiSeparated_comp _ _ _ D.subschemeι s
    (AlgebraicGeometry.instQuasiSeparatedOfMonoScheme D.subschemeι)
    (AlgebraicGeometry.IsSeparated.instQuasiSeparated s)

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in

/-- Cartier adjunction for the normalized complex over a field, when its ambient
value is an invertible module in a single degree. -/
private noncomputable def mixedCartierStep {k : Type u} [Field k] {W : Scheme.{u}}
    (s : W ⟶ Spec (.of k)) [IsProper s] (D : W.IdealSheafData)
    [Stacks.Divisors.IsEffectiveCartierDivisor D] (G : W.Modules)
    [Stacks.Ample.IsInvertibleModule W G] (d : ℤ)
    (e : (dualizingComplexOverField s).obj ≅ (DerivedCategory.singleFunctor W.Modules (-d)).obj G) :
    (dualizingComplexOverField (D.subschemeι ≫ s)).obj ≅
      (DerivedCategory.singleFunctor D.subscheme.Modules (1 - d)).obj (mixedNormalTensor D G) := by
  let Q := Stacks.Duality.closedQuotient D.subschemeι
  letI stdW := HasDerivedCategory.standard (SheafOfModules.{u} (structureSheafRing Q.X))
  letI stdD := HasDerivedCategory.standard (SheafOfModules.{u} (structureSheafRing Q.Z))
  letI locW : HasDerivedCategory.{u} (SheafOfModules.{u} (structureSheafRing Q.X)) :=
    AlgebraicGeometry.Scheme.Modules.hasDerivedCategory W
  letI locD : HasDerivedCategory.{u} (SheafOfModules.{u} (structureSheafRing Q.Z)) :=
    AlgebraicGeometry.Scheme.Modules.hasDerivedCategory D.subscheme
  let R := LocallySmall.derivedSheafHomExactSupport D.subschemeι
  let elem : R.obj ((DerivedCategory.singleFunctor W.Modules 0).obj G) ≅
      (DerivedCategory.singleFunctor D.subscheme.Modules 1).obj (mixedNormalTensor D G) :=
    R.mapIso ((StacksDraft.DerivedModel.modelSingleFunctorIso stdW locW 0).app G).symm ≪≫
      ((Stacks.Duality.AnyModel.derivedSheafHomExactSupportModelIso Q stdW stdD locW locD).app _).symm ≪≫
      (StacksDraft.DerivedModel.modelEquiv stdD locD).functor.mapIso (mixedCartierSingle D G) ≪≫
      (StacksDraft.DerivedModel.modelSingleFunctorIso stdD locD 1).app _
  letI : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian s
  letI : CompactSpace D.subscheme := QuasiCompact.compactSpace_of_compactSpace (D.subschemeι ≫ s)
  letI : QuasiSeparatedSpace D.subscheme := quasiSeparatedSpace_of_quasiSeparated (D.subschemeι ≫ s)
  letI := (LocallySmall.derivedModulePushforwardSheafHomExactSupportAdjunction D.subschemeι).rightAdjointCommShift ℤ
  have bounded : DerivedCategoryB.IsBoundedBelow (dualizingComplexOverField s).obj :=
    ⟨-d, fun n hn => (DerivedCategory.isZero_of_isGE _ (-d) n hn).of_iso
      ((DerivedCategory.homologyFunctor _ n).mapIso e)⟩
  exact relativeDualizingComplexClosedImmersionIso D.subschemeι s _ _
      ((pseudoCoherent_iff_locallyOfFiniteType _).2 inferInstance) _ bounded ≪≫
    R.mapIso (e ≪≫ (((DerivedCategory.singleFunctors W.Modules).shiftIso d (-d) 0 (by omega)).app G).symm) ≪≫
    (R.commShiftIso d).app _ ≪≫ (shiftFunctor _ d).mapIso elem ≪≫
    ((DerivedCategory.singleFunctors D.subscheme.Modules).shiftIso d (1 - d) 1 (by omega)).app _

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X Z : Scheme.{u}}

private theorem ambient_canonical_inv (s : X ⟶ Spec (.of k)) [v : IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3) : Stacks.Ample.IsInvertibleModule X (canonicalBundle s) := by
  letI : MMP.Mori.IsVariety k s := v.toIsVariety
  letI : SmoothOfRelativeDimension 3 s := MMP.Intersection.smoothOfRelativeDimension_of_isVariety s 3 dim
  exact Stacks.Discriminant.isInvertible_relativeDifferentialForms s 3

private theorem ambient_canonical_cancel (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3) :
    letI := ambient_canonical_inv s dim
    letI := PanelG.threefoldAnticanonicalInvertible s dim
    pointLineClass (sheafDual (canonicalBundle s)) + pointLineClass (canonicalBundle s) = 0 := by
  let K := canonicalBundle s
  let H := sheafDual K
  letI := ambient_canonical_inv s dim
  letI := PanelG.threefoldAnticanonicalInvertible s dim
  letI : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 K :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 (ambient_canonical_inv s dim)
  let e : H ⊗ K ≅ SheafOfModules.unit X.ringCatSheaf :=
    @asIso _ _ _ _ (Stacks.SheafOfModules.evaluation X.presheaf X.ringCatSheaf.2 K)
      (Stacks.SheafOfModules.Invertible.isIso_evaluation X.presheaf X.ringCatSheaf.2 K)
  exact (Stacks.SheafOfModules.picardClass_schemeTensor X H K _ _).symm.trans
    ((X.picardClass_eq_zero_iff _ _).2 ⟨e⟩)

private theorem normal_inv (D : X.IdealSheafData) [IsEffectiveCartierDivisor D]
    (G : X.Modules) [Stacks.Ample.IsInvertibleModule X G] :
    Stacks.Ample.IsInvertibleModule D.subscheme (mixedNormalTensor D G) := by
  letI : Stacks.Ample.IsInvertibleModule X (divisorSheaf D) :=
    Stacks.Divisors.isInvertible_divisorSheaf D
  let P := (Scheme.Modules.pullback D.subschemeι).obj (divisorSheaf D)
  let Q := (Scheme.Modules.pullback D.subschemeι).obj G
  letI hp : Stacks.Ample.IsInvertibleModule D.subscheme P :=
    isInvertible_pullbackObj D.subschemeι (divisorSheaf D)
  letI hq : Stacks.Ample.IsInvertibleModule D.subscheme Q := isInvertible_pullbackObj D.subschemeι G
  exact (Stacks.SheafOfModules.isInvertible_schemeTensor D.subscheme P Q
    (Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ hp)
    (Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ hq)).toAlgebraicGeometry

private theorem normal_class (D : X.IdealSheafData) [IsEffectiveCartierDivisor D]
    (G : X.Modules) [Stacks.Ample.IsInvertibleModule X G] :
    letI := normal_inv D G
    pointLineClass (mixedNormalTensor D G) =
      schemePullbackClassHom D.subschemeι (picardClass D + pointLineClass G) := by
  letI : Stacks.Ample.IsInvertibleModule X (divisorSheaf D) :=
    Stacks.Divisors.isInvertible_divisorSheaf D
  let P := (Scheme.Modules.pullback D.subschemeι).obj (divisorSheaf D)
  let Q := (Scheme.Modules.pullback D.subschemeι).obj G
  letI : Stacks.Ample.IsInvertibleModule D.subscheme P :=
    isInvertible_pullbackObj D.subschemeι (divisorSheaf D)
  letI : Stacks.Ample.IsInvertibleModule D.subscheme Q := isInvertible_pullbackObj D.subschemeι G
  have dp : schemePullbackClassHom D.subschemeι (picardClass D) = pointLineClass P :=
    DelPezzo.CubicPicard.pullbackClass_of_iso D.subschemeι (divisorSheaf D) P _ _ (Iso.refl _)
  have gq : schemePullbackClassHom D.subschemeι (pointLineClass G) = pointLineClass Q :=
    DelPezzo.CubicPicard.pullbackClass_of_iso D.subschemeι G Q _ _ (Iso.refl _)
  rw [map_add,dp,gq]
  exact Stacks.SheafOfModules.picardClass_schemeTensor D.subscheme P Q _ _

private theorem mixed_cancel (D : X.IdealSheafData) [IsEffectiveCartierDivisor D]
    (C : D.subscheme.IdealSheafData) [IsEffectiveCartierDivisor C]
    (K : X.Modules) [Stacks.Ample.IsInvertibleModule X K]
    (cancel : picardClass C + schemePullbackClassHom D.subschemeι (pointLineClass K) = 0) :
    Nonempty (mixedNormalTensor C (mixedNormalTensor D K) ≅
      (Scheme.Modules.pullback C.subschemeι).obj
        ((Scheme.Modules.pullback D.subschemeι).obj (divisorSheaf D))) := by
  letI : Stacks.Ample.IsInvertibleModule X (divisorSheaf D) :=
    Stacks.Divisors.isInvertible_divisorSheaf D
  let P := (Scheme.Modules.pullback D.subschemeι).obj (divisorSheaf D)
  let Q := (Scheme.Modules.pullback C.subschemeι).obj P
  letI : Stacks.Ample.IsInvertibleModule D.subscheme P :=
    isInvertible_pullbackObj D.subschemeι (divisorSheaf D)
  letI : Stacks.Ample.IsInvertibleModule C.subscheme Q := isInvertible_pullbackObj C.subschemeι P
  letI := normal_inv D K
  letI := normal_inv C (mixedNormalTensor D K)
  have dp : schemePullbackClassHom D.subschemeι (picardClass D) = pointLineClass P :=
    DelPezzo.CubicPicard.pullbackClass_of_iso D.subschemeι (divisorSheaf D) P _ _ (Iso.refl _)
  have pq : schemePullbackClassHom C.subschemeι (pointLineClass P) = pointLineClass Q :=
    DelPezzo.CubicPicard.pullbackClass_of_iso C.subschemeι P Q _ _ (Iso.refl _)
  have e : picardClass C + pointLineClass (mixedNormalTensor D K) = pointLineClass P := by
    rw [normal_class D K,map_add,add_left_comm,cancel,add_zero,dp]
  have eq : pointLineClass (mixedNormalTensor C (mixedNormalTensor D K)) = pointLineClass Q :=
    (normal_class C (mixedNormalTensor D K)).trans
      ((congrArg (schemePullbackClassHom C.subschemeι) e).trans pq)
  exact (C.subscheme.picardClass_eq_iff _ _ _ _).mp eq

set_option maxHeartbeats 900000 in
/-- First cut by an arbitrary effective Cartier divisor D, then by
the restriction of the ambient anticanonical class. The resulting
dualizing sheaf is the restriction of O(D) to the intersection. -/
theorem mixed_dualizing (s : X ⟶ Spec (.of k)) [v : IsProjectiveVariety k s]
    [Smooth s] (dim : topologicalKrullDim X = 3)
    (D : X.IdealSheafData) [IsEffectiveCartierDivisor D]
    (C : D.subscheme.IdealSheafData) [IsEffectiveCartierDivisor C] :
    letI := PanelG.threefoldAnticanonicalInvertible s dim
    letI : IsProper (C.subschemeι ≫ D.subschemeι ≫ s) := properPairCutProjection s D C
    picardClass C = schemePullbackClassHom D.subschemeι
      (pointLineClass (sheafDual (canonicalBundle s))) →
    Nonempty (dualizingSheafOverField (C.subschemeι ≫ D.subschemeι ≫ s) ≅
      (Scheme.Modules.pullback C.subschemeι).obj
        ((Scheme.Modules.pullback D.subschemeι).obj (divisorSheaf D))) := by
  intro cls
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
  letI : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated s
  letI : IsClosedImmersion D.subschemeι := IsClosedImmersion.instSubschemeι D
  letI : IsProper (D.subschemeι ≫ s) := properCutProjection s D
  letI : IsProper (C.subschemeι ≫ D.subschemeι ≫ s) := properPairCutProjection s D C
  letI : MMP.Mori.IsVariety k s := v.toIsVariety
  letI : SmoothOfRelativeDimension 3 s := MMP.Intersection.smoothOfRelativeDimension_of_isVariety s 3 dim
  letI := PanelG.threefoldAnticanonicalInvertible s dim
  letI := ambient_canonical_inv s dim
  let K := canonicalBundle s
  have cancel : picardClass C + schemePullbackClassHom D.subschemeι (pointLineClass K) = 0 := by
    rw [cls,← map_add,ambient_canonical_cancel s dim,map_zero]
  obtain ⟨e⟩ := mixed_cancel D C K cancel
  let ambient : (dualizingComplexOverField s).obj ≅
      (DerivedCategory.singleFunctor X.Modules (-3)).obj K :=
    (nonempty_relativeDualizingComplex_iso_and_relativeDualizingModule_iso_of_smooth s 3).1.some
  let Q := mixedNormalTensor D K
  letI : Stacks.Ample.IsInvertibleModule D.subscheme Q := normal_inv D K
  let surface : (dualizingComplexOverField (D.subschemeι ≫ s)).obj ≅
      (DerivedCategory.singleFunctor D.subscheme.Modules (-2)).obj Q := by
    simpa only [show (1:ℤ) - 3 = -2 by decide] using mixedCartierStep s D K 3 ambient
  let curve : (dualizingComplexOverField (C.subschemeι ≫ D.subschemeι ≫ s)).obj ≅
      (DerivedCategory.singleFunctor C.subscheme.Modules (-1)).obj (mixedNormalTensor C Q) := by
    simpa only [show (1:ℤ) - 2 = -1 by decide] using mixedCartierStep (D.subschemeι ≫ s) C Q 2 surface
  exact ⟨(DerivedCategory.homologyFunctor _ (-1)).mapIso curve ≪≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso _ (-1)).app _ ≪≫ e⟩

/-- The dimension of the canonical system of a proper integral curve. -/
theorem dualizing_count [IsAlgClosed k] [IsIntegral Z]
    (s : Z ⟶ Spec (.of k)) [IsProper s] (d : topologicalKrullDim Z = 1)
    (L : Z.Modules) [il : Stacks.Ample.IsInvertibleModule Z L]
    (can : L ≅ dualizingSheafOverField s) :
    2 * sections s (pointLineClass L) = invertibleCurveDegree k s d.le L + 2 := by
  letI : IsCurve k s := { toIsIntegral := inferInstance, topologicalKrullDim_eq_one := d }
  letI := fixedConstants_iso s (recognitionConstantRank s)
  let W := dualizingSheafOverField s
  letI : Stacks.SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.2 L :=
    Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ il
  letI hW : Stacks.SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.2 W :=
    Stacks.SheafOfModules.isInvertible_of_iso _ _ can
  letI : Stacks.Ample.IsInvertibleModule Z W := hW.toAlgebraicGeometry
  have rank : Module.finrank k (globalSectionsOverField k s L) = genus s :=
    (finrank_globalSectionsOverField k s L).trans
      ((finrank_cohomologyOverField_eq_of_iso k s can 0).trans
        (Stacks.Duality.finrank_cohomologyOverField_zero_dualizingSheafOverField s d.le))
  have degree : invertibleCurveDegree k s d.le L = 2 * (genus s : ℤ) - 2 :=
    (invertibleCurveDegree_eq_of_iso k s d.le can).trans
      (invertibleCurveDegree_dualizingSheafOverField_of_isInvertible k s d.le)
  have e : sections s (pointLineClass L) =
      (Module.finrank k (globalSectionsOverField k s L) : ℤ) := sections_global s L il
  rw [e,rank,degree]
  ring

end FanoThreefolds.PanelE.GenusBound.Conic
