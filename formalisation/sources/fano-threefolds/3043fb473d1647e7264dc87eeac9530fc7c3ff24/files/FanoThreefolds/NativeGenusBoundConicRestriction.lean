import FanoThreefolds.NativeGenusBoundCentreFrame
import FanoThreefolds.NativeGenusBoundProductGeometry
import FanoThreefolds.NativeGenusBoundConicBundle
import FanoThreefolds.NativeGenusBoundPointRestriction
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.AmpleTwistingSheaf
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.FiniteDominant

/-! Restrict both divisor classes on a smooth conic blowup to the actual
exceptional surface. The two restriction costs are three and six. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.Divisors (IsEffectiveCartierDivisor picardClass)
open Stacks.Picard (schemePullbackClassHom)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open FanoThreefolds.PanelB.DegreeBound.HighDegree (markingConic_integral markingConic_smooth)
open FanoThreefolds.PanelG.RegularCut (cutTwist)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Conic
open Flag GenericNormal

attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
attribute [local instance] PanelG.RegularCut.cutBaseInvertible PanelG.RegularCut.cutTwistInvertible
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X Y T : Scheme.{u}}

/-- The exceptional class has its divisor sign, so the mixed entry is negative. -/
def RestrictionNumbers (u : X ⟶ Spec (.of k)) (x z : X.picardGroup) : Prop :=
  ∃ surf : DelPezzo.IsSmoothProjectiveIntegralSurface u,
    let B := DelPezzo.CubicPicard.form u surf
    B x x = 0 ∧ B x z = -2 ∧ B z z = 0 ∧
      sections u x ≤ 3 ∧ sections u (x-z) ≤ 6

private theorem negate_restrictions {G : Type*} [AddCommGroup G]
    (B : G →+ G →+ ℤ) (h : G → ℤ) (x z : G)
    (xx : B x x = 0) (xz : B x z = 2) (zz : B z z = 0)
    (low : h x ≤ 3) (high : h (x + z) ≤ 6) :
    B x x = 0 ∧ B x (-z) = -2 ∧ B (-z) (-z) = 0 ∧ h x ≤ 3 ∧ h (x - -z) ≤ 6 := by
  refine ⟨xx,?_,?_,low,?_⟩
  · rw [map_neg (B x),xz]
  · rw [map_neg B,AddMonoidHom.neg_apply,map_neg (B z),neg_neg,zz]
  · rw [sub_neg_eq_add]
    exact high

private theorem negative_ruling [IsAlgClosed k] (t : T ⟶ Spec (.of k))
    [IsProper t] [IsProjectiveVariety k t] [Smooth t] (dt : topologicalKrullDim T = 1)
    (p : X ⟶ T) (r : X ⟶ AlgebraicGeometry.Proj (polyGrading k 1))
    (sq : IsPullback p r t (projToSpecCoeff k 1))
    (L : T.Modules) [Stacks.Ample.IsInvertibleModule T L] (amp : Scheme.Modules.IsAmple T L)
    (deg : invertibleCurveDegree k t dt.le L = 2) :
    RestrictionNumbers (p ≫ t) (schemePullbackClassHom p (pointLineClass L))
      (-(schemePullbackClassHom r (pointLineClass (X := AlgebraicGeometry.Proj (polyGrading k 1))
        (twistingSheaf (polyGrading k 1) 1)))) := by
  obtain ⟨surf,aa,ab,bb,low,high⟩ := line_product_invariants t dt p r sq L amp deg
  let s : X ⟶ Spec (.of k) := p ≫ t
  let B : X.picardGroup →+ X.picardGroup →+ ℤ := DelPezzo.CubicPicard.form.{u} s surf
  let x : X.picardGroup := schemePullbackClassHom p (pointLineClass L)
  let z : X.picardGroup := schemePullbackClassHom r
    (pointLineClass (X := AlgebraicGeometry.Proj (polyGrading k 1))
      (twistingSheaf (polyGrading k 1) 1))
  exact ⟨surf,negate_restrictions.{u+1} (G := X.picardGroup) B (sections.{u} s)
    x z aa ab bb low high⟩

private theorem ideal_negative (I : Y.IdealSheafData)
    (r : (exceptionalIdeal I).subscheme ⟶ AlgebraicGeometry.Proj (polyGrading k 1))
    (twist : (Scheme.Modules.pullback (exceptionalIdeal I).subschemeι).obj (exceptionalIdealModule I) ≅
      (Scheme.Modules.pullback r).obj (twistingSheaf (polyGrading k 1) 1)) :
    schemePullbackClassHom (exceptionalIdeal I).subschemeι (picardClass (exceptionalIdeal I)) =
      -(schemePullbackClassHom r (pointLineClass (X := AlgebraicGeometry.Proj (polyGrading k 1))
        (twistingSheaf (polyGrading k 1) 1))) := by
  let E := exceptionalIdeal I
  let T : (AlgebraicGeometry.Proj (polyGrading k 1)).Modules := twistingSheaf (polyGrading k 1) 1
  let F := (Scheme.Modules.pullback r).obj T
  letI iF : Stacks.Ample.IsInvertibleModule E.subscheme F := isInvertible_pullbackObj r T
  have eq : schemePullbackClassHom E.subschemeι (Stacks.Divisors.negativeTwistPicardClass E) =
      pointLineClass F :=
    DelPezzo.CubicPicard.pullbackClass_of_iso E.subschemeι (exceptionalIdealModule I) F
      (Stacks.Divisors.isInvertible_negativeTwist_picard E) _ twist
  have eq' : schemePullbackClassHom r (pointLineClass T) = pointLineClass F :=
    DelPezzo.CubicPicard.pullbackClass_of_iso r T F _ _ (Iso.refl _)
  rw [Stacks.Divisors.negativeTwistPicardClass_eq_neg,map_neg] at eq
  exact (neg_neg _).symm.trans (congrArg Neg.neg (eq.trans eq'.symm))

theorem standard_ample (k : Type u) [Field k] :
    Scheme.Modules.IsAmple (standard k).subscheme (cutTwist (standard k).subschemeι 1) :=
  isAmple_pullback_of_isFinite (standard k).subschemeι _
    ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple _ _).2
      (Stacks.ProjectiveSpace.isAmple_twistingSheaf_one k 2))

set_option maxHeartbeats 550000 in
theorem conic_restriction [IsAlgClosed k] [CharZero k]
    (s : Y ⟶ Spec (.of k)) [Smooth s]
    (f : (standard k).subscheme ⟶ Y) [IsClosedImmersion f]
    (tri : f ≫ s = (standard k).subschemeι ≫ projToSpecCoeff k 2)
    (fr : bundle f ≅ functions (standard k).subscheme ⊞ functions (standard k).subscheme)
    (H : Y.Modules) [Stacks.Ample.IsInvertibleModule Y H]
    (pol : (Scheme.Modules.pullback f).obj H ≅ cutTwist (standard k).subschemeι 1) :
    let b := blowUpToBase f.ker
    let E := exceptionalIdeal f.ker
    let R := schemePullbackClassHom E.subschemeι
    RestrictionNumbers (E.subschemeι ≫ b ≫ s)
      (R (schemePullbackClassHom b (pointLineClass H))) (R (picardClass E)) := by
  let b := blowUpToBase f.ker
  let E := exceptionalIdeal f.ker
  let t := (standard k).subschemeι ≫ projToSpecCoeff k 2
  let L := cutTwist (standard k).subschemeι 1
  letI : IsIntegral (standard k).subscheme := markingConic_integral k
  letI : IsProjectiveVariety k t := polynomial_variety (standard k).subschemeι
  letI : IsProper t := inferInstanceAs (IsProper ((standard k).subschemeι ≫ projToSpecCoeff k 2))
  letI : Smooth t := markingConic_smooth k
  letI : Smooth (f ≫ s) := by rw [tri]; exact markingConic_smooth k
  obtain ⟨p,r,centre,sq,⟨tw⟩⟩ := framed_exceptional_line_family s f fr
  have comm : E.subschemeι ≫ b = p ≫ f := centre.w
  have face : E.subschemeι ≫ b ≫ s = p ≫ t := by
    exact (Category.assoc E.subschemeι b s).symm.trans
      ((congrArg (· ≫ s) comm).trans ((Category.assoc p f s).trans (congrArg (p ≫ ·) tri)))
  have hL : schemePullbackClassHom f (pointLineClass H) = pointLineClass L :=
    DelPezzo.CubicPicard.pullbackClass_of_iso f H L _ _ pol
  have rh : schemePullbackClassHom E.subschemeι (schemePullbackClassHom b (pointLineClass H)) =
      schemePullbackClassHom p (pointLineClass L) := by
    rw [Point.pull_comp,comm,← Point.pull_comp,hL]
  have re := ideal_negative f.ker r tw
  rw [tri] at sq
  change RestrictionNumbers (E.subschemeι ≫ b ≫ s)
    (schemePullbackClassHom E.subschemeι (schemePullbackClassHom b (pointLineClass H)))
    (schemePullbackClassHom E.subschemeι (picardClass E))
  rw [face,rh,re]
  exact negative_ruling t (standard_dim k) p r sq L (standard_ample k) (standard_degree k)

/-- The costs on the conic and on the first infinitesimal neighbourhood. -/
theorem conic_cost [IsIntegral Y] [IsNormal Y] [IsNoetherian Y]
    (s : Y ⟶ Spec (.of k)) [IsProper s] (I : Y.IdealSheafData) (nz : I ≠ ⊥)
    (a : Y.picardGroup)
    (data : RestrictionNumbers ((exceptionalIdeal I).subschemeι ≫ blowUpToBase I ≫ s)
      (schemePullbackClassHom (exceptionalIdeal I).subschemeι
        (schemePullbackClassHom (blowUpToBase I) a))
      (schemePullbackClassHom (exceptionalIdeal I).subschemeι (picardClass (exceptionalIdeal I)))) :
    let b := blowUpToBase I
    let H := schemePullbackClassHom b a
    let z := picardClass (exceptionalIdeal I)
    sections s a ≤ sections (b ≫ s) (H-z) + 3 ∧
      sections s a ≤ sections (b ≫ s) (H-(2 : ℤ) • z) + 9 := by
  let b := blowUpToBase I
  let E := exceptionalIdeal I
  let H := schemePullbackClassHom b a
  let z := picardClass E
  let q := b ≫ s
  let R := schemePullbackClassHom E.subschemeι
  letI : IsIso b.c := isIso_c_blowUpToBase_of_isNormal I nz
  letI : IsProper q := inferInstanceAs (IsProper (blowUpToBase I ≫ s))
  obtain ⟨_,_,_,_,low,high⟩ := data
  have first := subtract_cartier q E H
  have second := subtract_cartier q E (H-z)
  change sections (E.subschemeι ≫ q) (R H) ≤ 3 at low
  change sections (E.subschemeι ≫ q) (R H-R z) ≤ 6 at high
  change sections q H ≤ sections q (H-z) + sections (E.subschemeι ≫ q) (R H) at first
  change sections q (H-z) ≤ sections q (H-z-z) + sections (E.subschemeι ≫ q) (R (H-z)) at second
  rw [map_sub] at second
  have eq : sections q H = sections s a := Point.sections_modification s b a
  change sections s a ≤ sections q (H-z) + 3 ∧ sections s a ≤ sections q (H-(2 : ℤ) • z) + 9
  rw [two_zsmul,← sub_sub]
  omega

end FanoThreefolds.PanelE.GenusBound.Conic
