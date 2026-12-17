import FanoThreefolds.NativeGenusBoundImageCurve
import FanoThreefolds.NativeGenusBoundImageData

/-! The two regular hyperplane cuts force index two on the image.
The Picard relation follows from an effective adjoint of zero degree
against an ample square, without any Picard rank assumption. -/

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open Stacks.Divisors (IsEffectiveCartierDivisor picardClass)
open Stacks.Picard (schemePullbackClassHom)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open FanoThreefolds.PanelG.RegularCut (cutTwist)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Ratio
open Flag

attribute [local instance] recognitionDivisorInvertible MvPolynomial.gradedAlgebra
  PanelG.RegularCut.cutTwistInvertible PanelG.RegularCut.cutBaseInvertible
@[instance_reducible] noncomputable local instance imageIndexTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}} {m : ℕ}

set_option maxHeartbeats 550000 in
private theorem index_on_flag (s : X ⟶ Spec (.of k)) [vx : IsProjectiveVariety k s]
    [Smooth s] (dx : topologicalKrullDim X = 3)
    (L : X.Modules) [iL : Stacks.Ample.IsInvertibleModule X L] (data : ImageData s dx L)
    (D : X.IdealSheafData) [IsEffectiveCartierDivisor D] [IsIntegral D.subscheme]
    (dd : topologicalKrullDim D.subscheme = 2) (cls : picardClass D = pointLineClass L)
    (C : D.subscheme.IdealSheafData) [IsEffectiveCartierDivisor C] [IsIntegral C.subscheme]
    (dc : topologicalKrullDim C.subscheme = 1)
    (cut : picardClass C = schemePullbackClassHom D.subschemeι (pointLineClass L))
    [SmoothOfRelativeDimension 1 (C.subschemeι ≫ D.subschemeι ≫ s)] :
    letI := PanelG.threefoldAnticanonicalInvertible s dx
    let h := pointLineClass L
    let a := pointLineClass (sheafDual (canonicalBundle s))
    let R := schemePullbackClassHom D.subschemeι
    let P := schemePullbackClassHom C.subschemeι
    let q := C.subschemeι ≫ D.subschemeι ≫ s
    letI := Stacks.Discriminant.isInvertible_relativeDifferentialForms q 1
    P (R ((2 : ℤ) • h - a)) = pointLineClass (Scheme.Hom.relativeDifferentialForms q 1) →
      a = (2 : ℤ) • h ∧ 4 * sections s h = sections s ((2 : ℤ) • h) + 5 := by
  intro h a R P q canon
  letI : IsIntegral X := vx.toIsVariety.toIsIntegral
  letI : IsProper s := isProper_of_isProjectiveMorphism s vx.isProjective
  letI : IsProper q := properPairCutProjection s D C
  let b := (2 : ℤ) • h - a
  let d := invertibleCurveDegreeHom k q dc.le
  let F := picardIntersection k s (𝟙 X) 3 dx.le
  have cmp (x : X.picardGroup) : F ![x,h,h] = d (P (R x)) :=
    image_curve_degree s dx D dd C dc h cls cut x
  have positive : 0 < d (P (R h)) := (image_cube_pos s dx L data.ample).trans_eq (cmp h)
  obtain ⟨one,two,adj⟩ := image_flag_ranks s dx L data.ample data.regular D cls C cut
  obtain ⟨eq,pos,zero⟩ := image_curve_equality q dc (P (R h)) (P (R b)) positive canon
    (sections s h) (sections s ((2 : ℤ) • h)) (sections s b) one two data.square adj data.adjoint
  have z : b = 0 :=
    class_zero_of_effective s dx L data.ample b pos ((cmp b).trans zero).le
  exact ⟨(sub_eq_zero.mp z).symm,eq⟩

private theorem two_adjunctions {G F E : Type u} [AddCommGroup G] [AddCommGroup F]
    [AddCommGroup E] (R : G →+ F) (P : F →+ E) (h a w : G) (v g : F) (b : E)
    (neg : w = -a) (first : v = R (w + h)) (pol : g = R h)
    (second : b = P (v + g)) :
    P (R ((2 : ℤ) • h - a)) = b := by
  rw [second,first,pol,← map_add,neg,two_zsmul]
  apply congrArg P
  apply congrArg R
  abel

private theorem index_iso (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dx : topologicalKrullDim X = 3)
    (L : X.Modules) [iL : Stacks.Ample.IsInvertibleModule X L] :
    letI := PanelG.threefoldAnticanonicalInvertible s dx
    pointLineClass (sheafDual (canonicalBundle s)) = (2 : ℤ) • pointLineClass L →
      Nonempty (sheafDual (canonicalBundle s) ≅ L ⊗ L) := by
  intro eq
  letI iA := PanelG.threefoldAnticanonicalInvertible s dx
  let T : X.Modules := L ⊗ L
  letI iT : Stacks.Ample.IsInvertibleModule X T :=
    inferInstanceAs (Stacks.Ample.IsInvertibleModule X (Scheme.Modules.tensorObj L L))
  have et : pointLineClass T = (2 : ℤ) • pointLineClass L := by
    rw [two_zsmul]
    exact Stacks.SheafOfModules.picardClass_schemeTensor X L L iL iL
  exact (X.picardClass_eq_iff (sheafDual (canonicalBundle s)) T iA iT).mp (eq.trans et.symm)

set_option maxHeartbeats 700000 in
/-- The smooth hyperplane used here may be kept for the surface comparison. -/
theorem image_index (s : X ⟶ Spec (.of k)) [vx : IsProjectiveVariety k s]
    [Smooth s] (dx : topologicalKrullDim X = 3)
    (L : X.Modules) [iL : Stacks.Ample.IsInvertibleModule X L] (data : ImageData s dx L)
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k m)) (pol : cutTwist j 1 ≅ L)
    (t : L.sections) (reg : IsRegularSection _ _ t) :
    let D := zeroScheme X L (t.eval (op ⊤))
    IsProjectiveVariety k (D.subschemeι ≫ s) → Smooth (D.subschemeι ≫ s) →
      topologicalKrullDim D.subscheme = 2 →
      Nonempty (sheafDual (canonicalBundle s) ≅ L ⊗ L) ∧
      4 * sections s (pointLineClass L) = sections s ((2 : ℤ) • pointLineClass L) + 5 := by
  intro D vd sm dd
  let r := D.subschemeι ≫ s
  letI : IsEffectiveCartierDivisor D :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X L t).2 reg
  letI : IsIntegral D.subscheme := vd.toIsVariety.toIsIntegral
  letI : IsProjectiveVariety k r := vd
  letI : Smooth r := sm
  letI : MMP.Mori.IsVariety k s := vx.toIsVariety
  letI : MMP.Mori.IsVariety k r := vd.toIsVariety
  letI : SmoothOfRelativeDimension 3 s :=
    MMP.Intersection.smoothOfRelativeDimension_of_isVariety s 3 dx
  letI : SmoothOfRelativeDimension 2 r :=
    MMP.Intersection.smoothOfRelativeDimension_of_isVariety r 2 dd
  let G := (Scheme.Modules.pullback D.subschemeι).obj L
  letI iG : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj D.subschemeι L
  have amp : Scheme.Modules.IsAmple D.subscheme G :=
    isAmple_pullback_of_isFinite D.subschemeι L data.ample
  let T : (AlgebraicGeometry.Proj (polyGrading k m)).Modules := twistingSheaf (polyGrading k m) 1
  let pol' : cutTwist (D.subschemeι ≫ j) 1 ≅ G :=
    ((Scheme.Modules.pullbackComp D.subschemeι j).app T).symm ≪≫
       (Scheme.Modules.pullback D.subschemeι).mapIso pol
  obtain ⟨u',reg',vc,sm',dc⟩ := image_member r 0 dd G amp (D.subschemeι ≫ j) pol'
  let C := zeroScheme D.subscheme G (u'.eval (op ⊤))
  let q := C.subschemeι ≫ r
  letI : IsEffectiveCartierDivisor C :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection D.subscheme G u').2 reg'
  letI : IsIntegral C.subscheme := vc.toIsVariety.toIsIntegral
  letI : MMP.Mori.IsVariety k q := vc.toIsVariety
  letI : Smooth q := sm'
  letI : SmoothOfRelativeDimension 1 q :=
    MMP.Intersection.smoothOfRelativeDimension_of_isVariety q 1 dc
  let R := schemePullbackClassHom D.subschemeι
  let P := schemePullbackClassHom C.subschemeι
  let h := pointLineClass L
  letI := PanelG.threefoldAnticanonicalInvertible s dx
  letI := image_canonical_inv s dx
  letI := Stacks.Discriminant.isInvertible_relativeDifferentialForms r 2
  letI := Stacks.Discriminant.isInvertible_relativeDifferentialForms q 1
  let a := pointLineClass (sheafDual (canonicalBundle s))
  let v := pointLineClass (Scheme.Hom.relativeDifferentialForms r 2)
  let b := pointLineClass (Scheme.Hom.relativeDifferentialForms q 1)
  have g : R h = pointLineClass G :=
    DelPezzo.CubicPicard.pullbackClass_of_iso D.subschemeι L G iL iG (Iso.refl _)
  have cls : picardClass D = h := image_member_class L t reg
  have cut : picardClass C = R h := (image_member_class G u' reg').trans g.symm
  have first : v = R (pointLineClass (canonicalBundle s) + h) :=
    image_adjunction s 1 L t reg
  have second : b = P (v + pointLineClass G) := image_adjunction r 0 G u' reg'
  have canon : P (R ((2 : ℤ) • h - a)) = b :=
    two_adjunctions R P h a _ v _ b (image_canonical_class s dx) first g.symm second
  obtain ⟨eq,rank⟩ := index_on_flag s dx L data D dd cls C dc cut canon
  exact ⟨index_iso s dx L eq,rank⟩

end FanoThreefolds.PanelE.GenusBound.Ratio
