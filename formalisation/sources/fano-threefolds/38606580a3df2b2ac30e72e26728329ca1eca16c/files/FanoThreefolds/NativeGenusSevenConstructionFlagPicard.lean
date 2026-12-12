import FanoThreefolds.NativeGenusSevenConstructionFlagAdjunction
import FanoThreefolds.NativeGenusSevenConstructionPicard
import FanoThreefolds.PanelBGrassmannianPicardAdjunction

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.AlgebraicGeometry.ProjBaseChange (polynomialComparison)
open FanoThreefolds.PanelG.RegularCut
open scoped Stacks.SmallDerivedModel

universe u
namespace FanoThreefolds.PanelE.GenusSeven.Flag
noncomputable section
@[instance_reducible] private local instance tensor (X : Scheme.{u}) : MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.2
attribute [local instance] MvPolynomial.gradedAlgebra cutTwistInvertible cutBaseInvertible
  FanoThreefolds.recognitionDivisorInvertible Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
variable {k : Type u} [Field k] {X : Scheme.{u}} (j : X ⟶ Plane k) [IsClosedImmersion j]

theorem embedded_projective [IsIntegral X] : IsProjectiveVariety k (j ≫ projToSpecCoeff k 15) := by
  let p := projToSpecCoeff k 15
  letI : IsProper p := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 15
  letI : IsVariety k (j ≫ p) := {}
  let b := (polynomialComparison k 15).iso
  have hb : b.hom ≫ p = (projectiveSpaceOver 15 (Spec (.of k)) ↘ Spec (.of k)) :=
    (polynomialComparison k 15).toBase
  exact (isProjectiveVariety_iff k (j ≫ p)).2 ⟨inferInstance,⟨15,j ≫ b.inv,inferInstance,
    by rw [Category.assoc,←hb,b.inv_hom_id_assoc]⟩⟩

private theorem positive_twist (a : ℤ) (ha : 0 < a) : Stacks.Ample.IsAmple X (cutTwist j a) := by
  let A := polyGrading k 15
  let P := Plane k
  let T := twistingSheaf A
  obtain ⟨e⟩ := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.nonempty_tensorPowModule_iso_twistingSheaf
    A (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 15) a
  letI (b : ℤ) : Stacks.Ample.IsInvertibleModule P (Stacks.Ample.tensorPowModule P (T 1) b) :=
    Stacks.Ample.isInvertibleModule_tensorPowModule P (T 1) b
  have cast : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha.le
  have pos : Stacks.Ample.IsAmple P (Stacks.Ample.tensorPowModule P (T 1) a) :=
    (congrArg (fun b : ℤ => Stacks.Ample.IsAmple P (Stacks.Ample.tensorPowModule P (T 1) b)) cast).mp
      (Stacks.AmplePositivePower.isAmple_tensorPowModule_of_isAmple (X := P) (T 1) a.toNat
        (by omega) (Stacks.ProjectiveSpace.isAmple_twistingSheaf_one k 15))
  apply (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X _).1
  exact isAmple_pullback_of_isFinite j (T a)
    (Scheme.Modules.isAmple_of_iso e ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple P _).2 pos))

variable (p : X ⟶ Spec (.of k))
private abbrev Hder (L : X.Modules) (q : ℤ) :=
  Stacks.Duality.derivedCohomologyOverField p ((DerivedCategory.singleFunctor X.Modules 0).obj L) q
private def HderIso {L M : X.Modules} (e : L ≅ M) (q : ℤ) : Hder p L q ≅ Hder p M q :=
  (derivedGlobalSectionsOver p ⋙ DerivedCategory.homologyFunctor (ModuleCat.{u} k) q).mapIso
    ((DerivedCategory.singleFunctor X.Modules 0).mapIso e)

variable [CharZero k] [IsProjectiveVariety k p] [Smooth p] {d : ℕ}
  (dim : topologicalKrullDim X = d)
include dim in
private theorem negative_twist (a : ℤ) (ha : 0 < a) (q : ℤ) (hq : q < d) :
    Subsingleton (Hder p (sheafDual (cutTwist j a)) q) := by
  let L := cutTwist j a
  have van := MMP.Mori.subsingleton_derivedCohomologyOverField_exteriorPower_tensor_dualSheaf_of_isAmple
    p ((MMP.Mori.isSmoothScheme_iff p).2 inferInstance) d dim L (positive_twist j a ha) 0 q
    (by simpa using hq)
  let z : Scheme.Modules.exteriorPower (Scheme.Hom.relativeDifferentials p) 0 ≅
      SheafOfModules.unit X.ringCatSheaf :=
    (SheafOfModules.algebras _ (Scheme.Hom.relativeDifferentials p)).exteriorPieceZeroIsoUnit
  let e := ((Stacks.SheafOfModules.Tensor.sheafTensor.{u,u,u,u,u} X.sheaf).mapIso z).app (sheafDual L) ≪≫
    Stacks.SheafOfModules.Invertible.tensorProductLeftUnitor X.presheaf X.ringCatSheaf.2 _
  exact (HderIso p e q).toLinearEquiv.toEquiv.subsingleton_congr.mp van

include dim in
private theorem intermediate (gen : Function.Surjective (Spinor.twistHom j)) (d4 : 4 ≤ d)
    (can : relativeTop p d ≅ cutTwist j (2-(d:ℤ))) : PicardIntermediateVanishing X := by
  intro A hA q q1 q3
  obtain ⟨a,ha⟩ := gen (X.picardClass A hA)
  obtain ⟨e⟩ := (X.picardClass_eq_iff _ _ _ _).1 ((Spinor.twistHom_apply j a).symm.trans ha)
  have sub : Subsingleton (Hder p (cutTwist j a) q) := by
    rcases lt_or_ge a 0 with neg | pos
    · have van := negative_twist j p dim (-a) (by omega) q (by exact_mod_cast (show q < d by omega))
      let eqv : cutTwist j a ≅ sheafDual (cutTwist j (-a)) :=
        Stacks.SheafOfModules.Invertible.tensorInverseIsoDualSheaf X.presheaf X.ringCatSheaf.2 _ _
          (cutTwistProduct j (-a) a 0 (by omega) ≪≫ cutTwistUnit j)
      exact (HderIso p eqv q).toLinearEquiv.toEquiv.subsingleton_congr.mpr van
    · let b : ℤ := a + d - 2
      have van := negative_twist j p dim b (by dsimp [b]; omega) ((d:ℤ)-q) (by omega)
      have dual := (MMP.Mori.subsingleton_dual_iff_subsingleton_exteriorPower_tensor p
        ((MMP.Mori.isSmoothScheme_iff p).2 inferInstance) d dim (cutTwist j b) ((d:ℤ)-q)).mp van
      change Subsingleton (Hder p (relativeTop p d ⊗ cutTwist j b) ((d:ℤ)-(d-q))) at dual
      rw [show (d:ℤ)-(d-q)=q by omega] at dual
      let f := whiskerRightIso can (cutTwist j b) ≪≫
        cutTwistProduct j (2-d) b a (by dsimp [b]; omega)
      exact (HderIso p f q).toLinearEquiv.toEquiv.subsingleton_congr.mp dual
  have v := (Stacks.Duality.cohomologyOverFieldLinearEquivDerivedCohomologyOverField k p
    (cutTwist j a) q).toEquiv.subsingleton_congr.mpr sub
  have z : IsZero (((Stacks.Cohomology.sectionsFunctor X ⊤).rightDerived q).obj (cutTwist j a)) :=
    @ModuleCat.isZero_of_subsingleton _ _ _ v
  exact z.of_iso (((Stacks.Cohomology.sectionsFunctor X ⊤).rightDerived q).mapIso e.symm)

private theorem lefStep [IsIntegral X] (d : ℕ) (big : 3 ≤ d) (l : Lin k)
    [Nonempty (stepIdeal j l).subscheme] [SmoothOfRelativeDimension (d+1) (j ≫ projToSpecCoeff k 15)]
    [SmoothOfRelativeDimension d ((stepIdeal j l).subschemeι ≫ j ≫ projToSpecCoeff k 15)]
    (can : canonicalType j (d+1)) (gen : Function.Surjective (Spinor.twistHom j)) :
    Function.Surjective (Spinor.twistHom ((stepIdeal j l).subschemeι ≫ j)) := by
  let D := stepIdeal j l
  let s := j ≫ projToSpecCoeff k 15
  letI := embedded_projective j
  letI : IsProper s := inferInstanceAs (IsProper (j ≫ projToSpecCoeff k 15))
  letI : IsProperVariety k s := IsProperVariety.mk
  letI := SmoothOfRelativeDimension.smooth (d+1) s
  have dim := topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field (d+1) s
  let t := cutSection j ⟨1,l⟩
  have reg := step_regular j l d
  have cut : zeroScheme X (cutTwist j 1) (t.eval (op ⊤)) = D := cutIdeal_eq_comap j ⟨1,l⟩
  letI : Stacks.Divisors.IsEffectiveCartierDivisor D :=
    cut ▸ (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection _ _ _).2 reg
  let e := invertibleSheafIsoZeroSchemeOfIsRegularSection (cutTwist j 1) t reg ≪≫
    eqToIso (congrArg Stacks.Divisors.divisorSheaf cut)
  have low : (3 : WithBot ℕ∞) ≤ topologicalKrullDim X := by rw [dim]; exact_mod_cast (show 3 ≤ d+1 by omega)
  have surj := PanelB.section_cartier_picard_surjective s low D
    (Scheme.Modules.isAmple_of_iso e (hyperplane_ample j)) (intermediate j s dim gen (by omega) can.some)
  intro c
  obtain ⟨y,rfl⟩ := surj c
  obtain ⟨n,rfl⟩ := gen y
  exact ⟨n,Stacks.SheafOfModules.pullbackPicardHom_comp_apply _ _ _⟩

theorem SmoothFlag.picard {G : Scheme.{u}} {b : G ⟶ Plane k} [IsClosedImmersion b] {r d : ℕ}
    {Z : Scheme.{u}} {i : Z ⟶ Plane k} (flag : SmoothFlag b r i d)
    (sm : SmoothOfRelativeDimension r (b ≫ projToSpecCoeff k 15)) (integ : IsIntegral G)
    (can : canonicalType b r) (gen : Function.Surjective (Spinor.twistHom b)) :
    3 ≤ d → Nonempty Z → Function.Surjective (Spinor.twistHom i) := by
  induction flag with
  | base => exact fun _ _ => gen
  | @cut Y f d prev l news ih =>
    intro floor ne
    letI : Nonempty (stepIdeal f l).subscheme := ne
    have ny : Nonempty Y := ne.map (stepIdeal f l).subschemeι.base
    letI := prev.closed
    letI : IsIntegral Y := prev.integral sm integ (by omega) ny
    letI := prev.smoothDim sm
    letI := news
    exact lefStep f d floor l (prev.canonical sm integ can (by omega) ny) (ih (by omega) ny)

end
end FanoThreefolds.PanelE.GenusSeven.Flag
