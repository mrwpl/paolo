import FanoThreefolds.NativeGenusBoundConicSurjective
import FanoThreefolds.NativeGenusBoundProductSeparation

/-! The actual exceptional surface of the free conic maps by the
complete scroll polarization. In particular it embeds scheme-theoretically. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open Stacks.Picard (schemePullbackClassHom)
open Stacks.Divisors (IsEffectiveCartierDivisor picardClass)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open MMP.Threefold.Bridges (twistOne)
open FanoThreefolds.PanelB.DegreeBound.HighDegree (markingConic_smooth)
open FanoThreefolds.PanelG.RegularCut (cutTwist)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Conic
open GenericNormal Point Flag LowGenus

attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] PanelG.RegularCut.cutBaseInvertible PanelG.RegularCut.cutTwistInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
@[instance_reducible] noncomputable local instance scrollRestrictionTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X Y Z : Scheme.{u}} {n : ℕ}

private theorem ruling_twist (I : Y.IdealSheafData)
    (r : (exceptionalIdeal I).subscheme ⟶ AlgebraicGeometry.Proj (polyGrading k 1))
    (tw : (Scheme.Modules.pullback (exceptionalIdeal I).subschemeι).obj (exceptionalIdealModule I) ≅
      (Scheme.Modules.pullback r).obj (twistOne k 1)) :
    -(schemePullbackClassHom (exceptionalIdeal I).subschemeι (picardClass (exceptionalIdeal I))) =
      schemePullbackClassHom r (pointLineClass (twistOne k 1)) := by
  let J := exceptionalIdeal I
  let F := (Scheme.Modules.pullback r).obj (twistOne k 1)
  letI : Stacks.Ample.IsInvertibleModule J.subscheme F := isInvertible_pullbackObj r (twistOne k 1)
  have e : schemePullbackClassHom J.subschemeι (Stacks.Divisors.negativeTwistPicardClass J) =
      pointLineClass F := DelPezzo.CubicPicard.pullbackClass_of_iso J.subschemeι
    (exceptionalIdealModule I) F (Stacks.Divisors.isInvertible_negativeTwist_picard J) _ tw
  have t : schemePullbackClassHom r (pointLineClass (twistOne k 1)) = pointLineClass F :=
    DelPezzo.CubicPicard.pullbackClass_of_iso r (twistOne k 1) F _ _ (Iso.refl _)
  rw [Stacks.Divisors.negativeTwistPicardClass_eq_neg,map_neg] at e
  exact e.trans t.symm

private theorem tensor_pullback (e : X ⟶ Y) (A : Y.Modules)
    [Stacks.Ample.IsInvertibleModule Y A]
    (p : X ⟶ AlgebraicGeometry.Proj (polyGrading k 2))
    (r : X ⟶ AlgebraicGeometry.Proj (polyGrading k 1))
    (cl : schemePullbackClassHom e (pointLineClass A) =
      schemePullbackClassHom p (pointLineClass (twistOne k 2)) +
      schemePullbackClassHom r (pointLineClass (twistOne k 1))) :
    Nonempty ((Scheme.Modules.pullback p).obj (twistOne k 2) ⊗
      (Scheme.Modules.pullback r).obj (twistOne k 1) ≅ (Scheme.Modules.pullback e).obj A) := by
  let M := (Scheme.Modules.pullback p).obj (twistOne k 2)
  let N := (Scheme.Modules.pullback r).obj (twistOne k 1)
  let P := (Scheme.Modules.pullback e).obj A
  letI : Stacks.Ample.IsInvertibleModule X M := isInvertible_pullbackObj p (twistOne k 2)
  letI : Stacks.Ample.IsInvertibleModule X N := isInvertible_pullbackObj r (twistOne k 1)
  letI : Stacks.Ample.IsInvertibleModule X P := isInvertible_pullbackObj e A
  have a : schemePullbackClassHom p (pointLineClass (twistOne k 2)) = pointLineClass M :=
    DelPezzo.CubicPicard.pullbackClass_of_iso p (twistOne k 2) M _ _ (Iso.refl _)
  have b : schemePullbackClassHom r (pointLineClass (twistOne k 1)) = pointLineClass N :=
    DelPezzo.CubicPicard.pullbackClass_of_iso r (twistOne k 1) N _ _ (Iso.refl _)
  have c : schemePullbackClassHom e (pointLineClass A) = pointLineClass P :=
    DelPezzo.CubicPicard.pullbackClass_of_iso e A P _ _ (Iso.refl _)
  have h : pointLineClass M + pointLineClass N = pointLineClass P :=
    ((congrArg₂ (· + ·) a b).symm.trans cl.symm).trans c
  exact (X.picardClass_eq_iff _ _ _ _).mp
    ((Stacks.SheafOfModules.picardClass_schemeTensor X M N _ _).trans h)

variable [IsAlgClosed k] [CharZero k]

set_option maxHeartbeats 550000 in
/-- The two ruling classes are computed on the geometric product itself.
The negative exceptional class is the pullback of the second twist. -/
theorem scroll_coordinates (s : Y ⟶ Spec (.of k)) [Smooth s]
    (i : (standard k).subscheme ⟶ Y) [IsClosedImmersion i]
    (tri : i ≫ s = (standard k).subschemeι ≫ projToSpecCoeff k 2)
    (fr : bundle i ≅ functions (standard k).subscheme ⊞ functions (standard k).subscheme)
    (H : Y.Modules) [Stacks.Ample.IsInvertibleModule Y H]
    (pol : (Scheme.Modules.pullback i).obj H ≅ cutTwist (standard k).subschemeι 1) :
    let f := blowUpToBase i.ker
    let J := exceptionalIdeal i.ker
    let t := (standard k).subschemeι ≫ projToSpecCoeff k 2
    let R := schemePullbackClassHom J.subschemeι
    ∃ (p : J.subscheme ⟶ (standard k).subscheme)
      (r : J.subscheme ⟶ AlgebraicGeometry.Proj (polyGrading k 1)),
      IsPullback p r t (projToSpecCoeff k 1) ∧ J.subschemeι ≫ f ≫ s = p ≫ t ∧
      R (schemePullbackClassHom f (pointLineClass H)) =
        schemePullbackClassHom p (pointLineClass (cutTwist (standard k).subschemeι 1)) ∧
      -(R (picardClass J)) = schemePullbackClassHom r (pointLineClass (twistOne k 1)) := by
  intro f J t R
  letI : Smooth (i ≫ s) := by rw [tri]; exact markingConic_smooth k
  obtain ⟨p,r,centre,sq,⟨tw⟩⟩ := framed_exceptional_line_family s i fr
  rw [tri] at sq
  have comm : J.subschemeι ≫ f = p ≫ i := centre.w
  refine ⟨p,r,sq,?_,?_,ruling_twist i.ker r tw⟩
  · exact (Category.assoc J.subschemeι f s).symm.trans
      ((congrArg (· ≫ s) comm).trans ((Category.assoc p i s).trans (congrArg (p ≫ ·) tri)))
  · have hL : schemePullbackClassHom i (pointLineClass H) =
        pointLineClass (cutTwist (standard k).subschemeι 1) :=
      DelPezzo.CubicPicard.pullbackClass_of_iso i H (cutTwist (standard k).subschemeι 1) _ _ pol
    change schemePullbackClassHom J.subschemeι (schemePullbackClassHom f (pointLineClass H)) = _
    rw [Point.pull_comp,comm,← Point.pull_comp,hL]

theorem centre_dimension (i : (standard k).subscheme ⟶ Y) [IsClosedImmersion i] :
    topologicalKrullDim i.ker.subscheme = 1 := by
  let e : (standard k).subscheme ≅ i.ker.subscheme := asIso i.toImage
  exact (IsHomeomorph.topologicalKrullDim_eq _ e.inv.homeomorph.isHomeomorph).trans (standard_dim k)

set_option maxHeartbeats 750000 in
theorem ConicProjection.exceptional_immersion
    (s : Y ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dy : topologicalKrullDim Y = 3) (v : AtVolume s dy (2*(n : ℤ)+8)) (large : 5 ≤ n)
    (i : (standard k).subscheme ⟶ Y) [IsClosedImmersion i]
    (tri : i ≫ s = (standard k).subschemeι ≫ projToSpecCoeff k 2)
    (fr : bundle i ≅ functions (standard k).subscheme ⊞ functions (standard k).subscheme)
    (pol : (Scheme.Modules.pullback i).obj (sheafDual (canonicalBundle s)) ≅
      cutTwist (standard k).subschemeι 1)
    (h : ConicProjection s dy i.ker n)
    (j : blowUp i.ker ⟶ Z) (u : Z ⟶ Spec (.of k)) [IsSeparated u]
    (face : j ≫ u = blowUpToBase i.ker ≫ s)
    (L : Z.Modules) [Stacks.Ample.IsInvertibleModule Z L]
    (pj : (Scheme.Modules.pullback j).obj L ≅ sheafDual (canonicalBundle (blowUpToBase i.ker ≫ s)))
    (full : Function.Surjective (pullbackSectionTop j L)) :
    IsClosedImmersion ((exceptionalIdeal i.ker).subschemeι ≫ j) := by
  have sur := (ConicProjection.full_restriction s dy v large i.ker
    (centre_dimension i).le h).2.2.2
  obtain ⟨_,vx,sm,dx,cls,_⟩ := h
  let f := blowUpToBase i.ker
  let J := exceptionalIdeal i.ker
  let q := f ≫ s
  let A := sheafDual (canonicalBundle q)
  let H := sheafDual (canonicalBundle s)
  letI : IsProjectiveVariety k q := vx
  letI : Smooth q := sm
  letI : IsProper q := isProper_of_isProjectiveMorphism q vx.isProjective
  letI : IsEffectiveCartierDivisor J := Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal i.ker
  letI : Stacks.Ample.IsInvertibleModule (blowUp i.ker) A := PanelG.threefoldAnticanonicalInvertible q dx
  letI : Stacks.Ample.IsInvertibleModule Y H := PanelG.threefoldAnticanonicalInvertible s dy
  obtain ⟨p,r,sq,base,rh,re⟩ := scroll_coordinates s i tri fr H pol
  let a := (standard k).subschemeι
  let P := p ≫ a
  have tp : P ≫ projToSpecCoeff k 2 = J.subschemeι ≫ q :=
    (Category.assoc p a _).trans base.symm
  have tr : r ≫ projToSpecCoeff k 1 = J.subschemeι ≫ q := sq.w.symm.trans base.symm
  have joint : ∀ {U : Scheme.{u}} (b c : U ⟶ J.subscheme),
      b ≫ P = c ≫ P → b ≫ r = c ≫ r → b = c := by
    intro U b c hp hr
    exact sq.hom_ext ((cancel_mono a).mp
      ((Category.assoc b p a).trans (hp.trans (Category.assoc c p a).symm))) hr
  have cp : schemePullbackClassHom a (pointLineClass (twistOne k 2)) =
      pointLineClass (cutTwist a 1) :=
    DelPezzo.CubicPicard.pullbackClass_of_iso a (twistOne k 2) (cutTwist a 1) _ _ (Iso.refl _)
  have cp' : schemePullbackClassHom P (pointLineClass (twistOne k 2)) =
      schemePullbackClassHom p (pointLineClass (cutTwist a 1)) :=
    (Point.pull_comp p a _).symm.trans (congrArg (schemePullbackClassHom p) cp)
  have cl : pointLineClass A = schemePullbackClassHom f (pointLineClass H) - picardClass J := cls
  have c : schemePullbackClassHom J.subschemeι (pointLineClass A) =
      schemePullbackClassHom P (pointLineClass (twistOne k 2)) +
      schemePullbackClassHom r (pointLineClass (twistOne k 1)) := by
    rw [cl,map_sub,sub_eq_add_neg]
    exact congrArg₂ (· + ·) (rh.trans cp'.symm) re
  obtain ⟨tensor⟩ := tensor_pullback J.subschemeι A P r c
  exact product_immersion q J.subschemeι A P tp r tr joint tensor sur j u face L pj full

end FanoThreefolds.PanelE.GenusBound.Conic
