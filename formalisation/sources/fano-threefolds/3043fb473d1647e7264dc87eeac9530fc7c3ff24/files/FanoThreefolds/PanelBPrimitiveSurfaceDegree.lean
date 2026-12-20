import FanoThreefolds.CubicAdjunction
import FanoThreefolds.RecognitionTwists
import FanoThreefolds.RecognitionSectionsMember
import FanoThreefolds.PanelBCartierCutDegree
import DelPezzo.MinimalDelPezzoPicardPair
import FanoThreefolds.PanelBRestartBoundSmoothSection
import DelPezzo.Classification

section
open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace
open Stacks.Ample (tensorPowModule tensorPowModuleAddIso tensorPowModuleOneIso tensorPowModuleZeroIso)

universe u

namespace FanoThreefolds.PanelB.DegreeBound

attribute [local instance] recognitionDivisorInvertible FanoThreefolds.recognitionTwistsMonoidal

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
  (s : X ⟶ Spec (.of k)) [hX : IsProjectiveVariety k s] [Smooth s]
  (hd : topologicalKrullDim X = 3) (H : X.Modules) [invH : Stacks.Ample.IsInvertibleModule X H]
  (sq : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))

include hd sq in
/-- Adjunction for a supplied smooth integral Cartier hyperplane. Its relative two-form sheaf is the inverse of the restricted polarization. -/
theorem regularHyperplane_dual_canonical (t : H.sections)
    (reg : IsRegularSection X.sheaf.obj X.ringCatSheaf.2 t)
    (sm : Smooth ((zeroScheme X H (t.eval (op ⊤))).subschemeι ≫ s))
    (integral : IsIntegral (zeroScheme X H (t.eval (op ⊤))).subscheme)
    (dim : topologicalKrullDim (zeroScheme X H (t.eval (op ⊤))).subscheme = 2) :
    let D := zeroScheme X H (t.eval (op ⊤))
    let r := D.subschemeι ≫ s
    let W := Scheme.Hom.relativeDifferentialForms r 2
    let G := (Scheme.Modules.pullback D.subschemeι).obj H
    IsProjectiveVariety k r ∧ Nonempty (W ⊗ G ≅ 𝟙_ D.subscheme.Modules) ∧
      Nonempty (G ≅ sheafDual W) := by
  classical
  let D := zeroScheme X H (t.eval (op ⊤))
  let i := D.subschemeι
  let r := i ≫ s
  letI : IsIntegral X := hX.toIsVariety.toIsIntegral
  letI : IsIntegral D.subscheme := integral
  letI : Smooth r := sm
  letI : IsVariety k r := {}
  have pr : IsProjectiveMorphism r := by
    obtain ⟨n,j,hj,pres⟩ := hX.isProjective
    letI : IsClosedImmersion j := hj
    refine ⟨n,i ≫ j,inferInstance,?_⟩
    rw [Category.assoc,pres]
  letI : IsProjectiveVariety k r := { isProjective := pr }
  letI : MMP.Mori.IsVariety k s := hX.toIsVariety
  letI : MMP.Mori.IsVariety k r := inferInstanceAs (IsVariety k r)
  letI : SmoothOfRelativeDimension 3 s := MMP.Intersection.smoothOfRelativeDimension_of_isVariety s 3 hd
  letI : SmoothOfRelativeDimension 2 r := MMP.Intersection.smoothOfRelativeDimension_of_isVariety r 2 dim
  let N := tensorPowModule X H (-1)
  let w := canonicalBundle s
  let W := Scheme.Hom.relativeDifferentialForms r 2
  letI : SymmetricCategory D.subscheme.Modules :=
    Stacks.SheafOfModules.sheafTensorSymmetric D.subscheme.sheaf.obj D.subscheme.ringCatSheaf.2
  let G := (Scheme.Modules.pullback i).obj H
  let T := (Scheme.Modules.pullback i).obj N
  letI : Stacks.Ample.IsInvertibleModule X N := Stacks.Ample.isInvertibleModule_tensorPowModule X H (-1)
  letI wi : Stacks.Ample.IsInvertibleModule D.subscheme W := Stacks.Discriminant.isInvertible_relativeDifferentialForms r 2
  letI gi : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj i H
  letI wI : Stacks.SheafOfModules.IsInvertible D.subscheme.presheaf D.subscheme.ringCatSheaf.2 W :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 wi
  letI gI : Stacks.SheafOfModules.IsInvertible D.subscheme.presheaf D.subscheme.ringCatSheaf.2 G :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 gi
  let evX : N ⊗ H ≅ 𝟙_ X.Modules := whiskerLeftIso N (tensorPowModuleOneIso X H).symm ≪≫
    tensorPowModuleAddIso X H (-1) 1 ≪≫ tensorPowModuleZeroIso X H
  let evD : T ⊗ G ≅ 𝟙_ D.subscheme.Modules :=
    (Stacks.Tag01VSPullbackTensor.schemePullbackTensorIso i N H).symm ≪≫
    (Scheme.Modules.pullback i).mapIso evX ≪≫ pullbackObjUnitIsoUnit i
  let con := conormalShortComplexX₁ZeroSchemeIso X H t N evX reg s
  let adj : (Scheme.Modules.pullback i).obj w ≅ T ⊗ W :=
    Stacks.Conormal.pullbackExteriorPowerIsoConormalTensor i s 1 ≪≫ whiskerRightIso con W
  let wh : w ⊗ H ≅ N := whiskerLeftIso w (tensorPowModuleOneIso X H).symm ≪≫
    (recognitionCanonicalTensorPowerIso s hd H sq 1).some
  let wn : W ≅ T := (λ_ W).symm ≪≫ whiskerRightIso evD.symm W ≪≫
    whiskerRightIso (β_ T G) W ≪≫ α_ G T W ≪≫ whiskerLeftIso G adj.symm ≪≫
    (β_ G ((Scheme.Modules.pullback i).obj w)) ≪≫
    (Stacks.Tag01VSPullbackTensor.schemePullbackTensorIso i w H).symm ≪≫ (Scheme.Modules.pullback i).mapIso wh
  let wg : W ⊗ G ≅ 𝟙_ D.subscheme.Modules := whiskerRightIso wn G ≪≫ evD
  let anti : G ≅ sheafDual W :=
    Stacks.SheafOfModules.Invertible.tensorInverseIsoDualSheaf D.subscheme.presheaf D.subscheme.ringCatSheaf.2 W G wg
  exact ⟨inferInstance,⟨wg⟩,⟨anti⟩⟩

end FanoThreefolds.PanelB.DegreeBound
end

section
open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace
open Stacks.Ample (tensorPowModule tensorPowModuleAddIso tensorPowModuleOneIso tensorPowModuleZeroIso)

universe u

namespace FanoThreefolds.PanelB.DegreeBound

attribute [local instance] recognitionDivisorInvertible FanoThreefolds.recognitionTwistsMonoidal

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
  (s : X ⟶ Spec (.of k)) [hX : IsProjectiveVariety k s] [Smooth s]
  (hd : topologicalKrullDim X = 3) (H : X.Modules) [invH : Stacks.Ample.IsInvertibleModule X H]
  (ample : Scheme.Modules.IsAmple X H) (sq : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))

include ample sq in
/-- On an actual smooth integral fundamental surface the conormal determinant
identifies the anticanonical bundle with the restriction of the original polarization.
Its ordinary canonical square is the original triple intersection. -/
theorem adjointSurface_of_regular_member (t : H.sections)
    (reg : IsRegularSection X.sheaf.obj X.ringCatSheaf.2 t)
    (sm : Smooth ((zeroScheme X H (t.eval (op ⊤))).subschemeι ≫ s))
    (integral : IsIntegral (zeroScheme X H (t.eval (op ⊤))).subscheme)
    (dim : topologicalKrullDim (zeroScheme X H (t.eval (op ⊤))).subscheme = 2) :
    let D := zeroScheme X H (t.eval (op ⊤))
    let r := D.subschemeι ≫ s
    DelPezzo.IsSmoothProjectiveIntegralSurface r ∧
      Nonempty ((Scheme.Modules.pullback D.subschemeι).obj H ≅ DelPezzo.anticanonicalBundle r) ∧
      DelPezzo.IntrinsicAnticanonicalAmple r ∧
      DelPezzo.CanonicalSquareIs r (selfIntersectionNumber k s (𝟙 X) 3 hd.le H) := by
  classical
  let D := zeroScheme X H (t.eval (op ⊤))
  let i := D.subschemeι
  let r := i ≫ s
  letI : IsIntegral X := hX.toIsVariety.toIsIntegral
  letI : IsIntegral D.subscheme := integral
  letI : Smooth r := sm
  obtain ⟨projective,⟨wg⟩,⟨anti⟩⟩ :=
    regularHyperplane_dual_canonical s hd H sq t reg sm integral dim
  letI : IsProjectiveVariety k r := projective
  letI : MMP.Mori.IsVariety k s := hX.toIsVariety
  letI : MMP.Mori.IsVariety k r := projective.toIsVariety
  letI : SmoothOfRelativeDimension 3 s := MMP.Intersection.smoothOfRelativeDimension_of_isVariety s 3 hd
  letI : SmoothOfRelativeDimension 2 r := MMP.Intersection.smoothOfRelativeDimension_of_isVariety r 2 dim
  let W := DelPezzo.canonicalBundle r
  let G := (Scheme.Modules.pullback i).obj H
  letI wi : Stacks.Ample.IsInvertibleModule D.subscheme W := Stacks.Discriminant.isInvertible_relativeDifferentialForms r 2
  letI gi : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj i H
  letI wI : Stacks.SheafOfModules.IsInvertible D.subscheme.presheaf D.subscheme.ringCatSheaf.2 W :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 wi
  letI gI : Stacks.SheafOfModules.IsInvertible D.subscheme.presheaf D.subscheme.ringCatSheaf.2 G :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 gi
  letI ai : Stacks.Ample.IsInvertibleModule D.subscheme (DelPezzo.anticanonicalBundle r) :=
    (Stacks.SheafOfModules.isInvertible_of_iso D.subscheme.presheaf D.subscheme.ringCatSheaf.2 anti).toAlgebraicGeometry
  have hA := @Scheme.Modules.isAmple_of_iso D.subscheme G (DelPezzo.anticanonicalBundle r)
    gi ai anti (Scheme.Modules.isAmple_modulePullback_of_isClosedImmersion i H ample)
  refine ⟨⟨inferInstance,sm,dim⟩,⟨anti⟩,⟨wi,ai,(Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple _ _).1 hA⟩,?_⟩
  let v := Stacks.SheafOfModules.picardClass _ _ W wI
  let b := Stacks.SheafOfModules.picardClass _ _ G gI
  have neg : b = -v := Stacks.SheafOfModules.picardClass_eq_neg_of_isTrivial_tensorSheaf D.subscheme W G wI gI
    (Stacks.SheafOfModules.isInvertible_schemeTensor D.subscheme W G wI gI) ⟨wg⟩
  let B := DelPezzo.surfacePicardForm r dim.le
  have twoNeg : B b b = B v v := by
    rw [neg]
    calc
      (B (-v)) (-v) = (-B v) (-v) :=
        congrArg (fun T : Stacks.Picard.ofScheme D.subscheme →+ ℤ => T (-v)) (map_neg B v)
      _ = -((B v) (-v)) := rfl
      _ = B v v := (congrArg Neg.neg (map_neg (B v) v)).trans (neg_neg _)
  have pp : DelPezzo.surfacePair r dim.le W W = DelPezzo.surfacePair r dim.le G G :=
    (DelPezzo.surfacePicardForm_picardClass r dim.le W W).symm.trans
      (twoNeg.symm.trans (DelPezzo.surfacePicardForm_picardClass r dim.le G G))
  apply (DelPezzo.canonicalSquareIs_iff r dim.le _).2
  refine pp.trans ?_
  letI : Stacks.Divisors.IsEffectiveCartierDivisor D :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X H t).2 reg
  letI := DelPezzo.invertible_pair G G
  have restrict := FanoThreefolds.PanelB.selfIntersection_cartier_cut s i 2 hd.le dim H D
    (Scheme.IdealSheafData.ker_subschemeι D) dim.le (invertibleSheafIsoZeroSchemeOfIsRegularSection H t reg)
  exact (intersectionNumber_congr_family k r (𝟙 D.subscheme) 2 dim.le
    (L := ![G,G]) (M := fun _ => G) (funext fun j => by fin_cases j <;> rfl)).trans restrict

end FanoThreefolds.PanelB.DegreeBound
end

section
open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace
open Stacks.Ample (tensorPowModule tensorPowModuleAddIso tensorPowModuleOneIso tensorPowModuleZeroIso)

universe u

namespace FanoThreefolds.PanelB.DegreeBound

attribute [local instance] recognitionDivisorInvertible FanoThreefolds.PanelB.recognitionFixedMonoidal

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
  (s : X ⟶ Spec (.of k)) [hX : IsProjectiveVariety k s] [Smooth s]
  (hd : topologicalKrullDim X = 3) (H : X.Modules) [invH : Stacks.Ample.IsInvertibleModule X H]
  (ample : Scheme.Modules.IsAmple X H) (sq : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))

include ample sq in
/-- The genuine classified hyperplane del Pezzo surface has degree equal to
the volume of the primitive threefold polarization. -/
theorem primitive_degree_le_nine
    (gen : Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H invH))) :
    selfIntersectionNumber k s (𝟙 X) 3 hd.le H ≤ 9 := by
  classical
  by_cases large : 3 ≤ selfIntersectionNumber k s (𝟙 X) 3 hd.le H
  · obtain ⟨t,_,reg,sm,int,dim⟩ := primitive_smooth_hyperplane s hd H ample sq gen large
    obtain ⟨hs,_,amp,ks⟩ := adjointSurface_of_regular_member s hd H ample sq t reg sm int dim
    have occurs : DelPezzo.DelPezzoDegreeOccurs k (selfIntersectionNumber k s (𝟙 X) 3 hd.le H) :=
      ⟨_,_,hs,amp,ks⟩
    exact (DelPezzo.classification_range_of_degreeOccurs k _ occurs).2
  · omega

end FanoThreefolds.PanelB.DegreeBound
end

