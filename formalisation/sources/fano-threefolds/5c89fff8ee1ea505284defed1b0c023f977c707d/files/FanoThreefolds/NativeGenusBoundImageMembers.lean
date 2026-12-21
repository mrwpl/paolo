import FanoThreefolds.NativeGenusBoundImageFlag
import FanoThreefolds.APIK3SectionsUnit01
import FanoThreefolds.PanelEResidualProperCentreVariety
import StacksFrontier.AlgebraicGeometry.AmpleSectionConnected.Connected
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.RegularStalk
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.ClosedPoint
import StacksFrontier.RingTheory.Regular.AscentAlongRegularRingHom
import StacksFrontier.AlgebraicGeometry.Conormal.AdjunctionFormula
import StacksFrontier.AlgebraicGeometry.Divisors.ConormalZeroScheme
import DelPezzo.CubicLinesPicardClasses

/-! Bertini and adjunction in the actual image polarization. The linear
system used for Bertini may be smaller than the complete linear system. -/

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open Stacks.Divisors (IsEffectiveCartierDivisor picardClass)
open Stacks.Picard (schemePullbackClassHom)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open Stacks.Ample (tensorPowModule tensorPowModuleOneIso tensorPowModuleAddIso tensorPowModuleZeroIso)
open FanoThreefolds.PanelG.RegularCut (cutTwist)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Ratio
attribute [local instance] recognitionDivisorInvertible MvPolynomial.gradedAlgebra
  PanelG.RegularCut.cutTwistInvertible PanelG.RegularCut.cutBaseInvertible
@[instance_reducible] noncomputable local instance imageMemberTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X : Scheme.{u}} {m : ℕ}

private theorem smooth_depth (s : X ⟶ Spec (.of k)) (d : ℕ)
    [SmoothOfRelativeDimension (d+2) s] [Smooth s] (x : X) (hx : IsClosed ({x} : Set X)) :
    (2 : ℕ∞) ≤ Module.depth (X.presheaf.stalk x) (IsLocalRing.maximalIdeal _) (X.presheaf.stalk x) := by
  letI := isRegularLocalRing_stalk_of_smooth_over_field s x
  have eqn := (IsRegularLocalRing.isRegular_and_isRegularLocalRing_quotient_and_isMaximalCohenMacaulay
    (X.presheaf.stalk x)).2
  change ((Module.depth (X.presheaf.stalk x) (IsLocalRing.maximalIdeal _) (X.presheaf.stalk x) : ℕ∞) :
    WithBot ℕ∞) = _ at eqn
  apply WithBot.coe_le_coe.mp
  rw [eqn, ← topologicalKrullDimAt_eq_krullDimOfRing_stalk k X s x hx,
    topologicalKrullDimAt_eq_of_smoothOfRelativeDimension_over_field (d+2) s]
  exact WithBot.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (show 2 ≤ d+2 by omega))

private theorem projective_member (s : X ⟶ Spec (.of k)) [vx : IsProjectiveVariety k s]
    (D : X.IdealSheafData) (integral : IsIntegral D.subscheme) :
    IsProjectiveVariety k (D.subschemeι ≫ s) := by
  letI : IsProper s := isProper_of_isProjectiveMorphism s vx.isProjective
  have memberVariety := isVariety_of_integral_proper (D.subschemeι ≫ s) integral (properCutProjection s D)
  refine { toIsVariety := memberVariety, isProjective := ?_ }
  obtain ⟨n,i,hi,face⟩ := vx.isProjective
  letI : IsClosedImmersion i := hi
  refine ⟨n,D.subschemeι ≫ i,inferInstance,?_⟩
  rw [Category.assoc,face]

theorem image_member [IsAlgClosed k] [CharZero k]
    (s : X ⟶ Spec (.of k)) [vx : IsProjectiveVariety k s] [Smooth s]
    (d : ℕ) (dx : topologicalKrullDim X = ((d+2 : ℕ) : WithBot ℕ∞))
    (L : X.Modules) [iL : Stacks.Ample.IsInvertibleModule X L]
    (amp : Scheme.Modules.IsAmple X L)
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k m)) (pol : cutTwist j 1 ≅ L) :
    ∃ t : L.sections, IsRegularSection _ _ t ∧
      let D := zeroScheme X L (t.eval (op ⊤))
      IsProjectiveVariety k (D.subschemeι ≫ s) ∧ Smooth (D.subschemeι ≫ s) ∧
      topologicalKrullDim D.subscheme = ((d+1 : ℕ) : WithBot ℕ∞) := by
  letI : IsIntegral X := vx.toIsVariety.toIsIntegral
  letI : IsProper s := isProper_of_isProjectiveMorphism s vx.isProjective
  letI : IsVariety k s := vx.toIsVariety
  letI : MMP.Mori.IsVariety k s := vx.toIsVariety
  letI := MMP.Intersection.smoothOfRelativeDimension_of_isVariety s (d+2) dx
  obtain ⟨t,ne,sm⟩ := API20261207.exists_smooth_polarized_member s L j pol
  have reg := isRegularSection_of_eval_top_ne_zero L t ne
  let D := zeroScheme X L (t.eval (op ⊤))
  letI : Smooth (D.subschemeι ≫ s) := sm
  letI : ConnectedSpace D.subscheme :=
    Stacks.AmpleSectionConnected.connectedSpace_zeroScheme_of_isAmple k s L
      (inst := iL) amp t reg (smooth_depth s d)
  letI : IsIntegral D.subscheme := Stacks.Chow.isIntegral_of_connectedSpace_of_smooth (D.subschemeι ≫ s)
  letI eff : IsEffectiveCartierDivisor D :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X L t).2 reg
  exact ⟨t,reg,projective_member s D inferInstance,sm,
    topologicalKrullDim_subscheme_of_isEffectiveCartierDivisor k s D eff (d := d+1) dx⟩

theorem image_member_class (L : X.Modules) [iL : Stacks.Ample.IsInvertibleModule X L]
    (t : L.sections) (reg : IsRegularSection _ _ t) :
    let D := zeroScheme X L (t.eval (op ⊤))
    letI : IsEffectiveCartierDivisor D :=
      (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X L t).2 reg
    picardClass D = pointLineClass L := by
  intro D
  letI : IsEffectiveCartierDivisor D :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X L t).2 reg
  exact (X.picardClass_eq_iff _ _ _ _).2 ⟨(invertibleSheafIsoZeroSchemeOfIsRegularSection L t reg).symm⟩

set_option maxHeartbeats 550000 in
/-- Integral adjunction in the Picard group at either step. -/
theorem image_adjunction (s : X ⟶ Spec (.of k)) (d : ℕ)
    [SmoothOfRelativeDimension (d+2) s]
    (L : X.Modules) [iL : Stacks.Ample.IsInvertibleModule X L]
    (t : L.sections) (reg : IsRegularSection _ _ t) :
    let i := (zeroScheme X L (t.eval (op ⊤))).subschemeι
    ∀ [sm : SmoothOfRelativeDimension (d+1) (i ≫ s)],
      letI := Stacks.Discriminant.isInvertible_relativeDifferentialForms s (d+2)
      letI := Stacks.Discriminant.isInvertible_relativeDifferentialForms (i ≫ s) (d+1)
      pointLineClass (Scheme.Hom.relativeDifferentialForms (i ≫ s) ((d+1 : ℕ) : ℤ)) =
        schemePullbackClassHom i (pointLineClass
          (Scheme.Hom.relativeDifferentialForms s ((d+2 : ℕ) : ℤ)) + pointLineClass L) := by
  intro i sm
  let D := zeroScheme X L (t.eval (op ⊤))
  let R := schemePullbackClassHom i
  let K : X.Modules := Scheme.Hom.relativeDifferentialForms s ((d+2 : ℕ) : ℤ)
  let W : D.subscheme.Modules := Scheme.Hom.relativeDifferentialForms (i ≫ s) ((d+1 : ℕ) : ℤ)
  let N := tensorPowModule X L (-1)
  let T := (Scheme.Modules.pullback i).obj N
  letI iN : Stacks.Ample.IsInvertibleModule X N := Stacks.Ample.isInvertibleModule_tensorPowModule X L (-1)
  letI iT : Stacks.Ample.IsInvertibleModule D.subscheme T := isInvertible_pullbackObj i N
  letI iK : Stacks.Ample.IsInvertibleModule X K :=
    Stacks.Discriminant.isInvertible_relativeDifferentialForms s (d+2)
  letI iW : Stacks.Ample.IsInvertibleModule D.subscheme W :=
    Stacks.Discriminant.isInvertible_relativeDifferentialForms (i ≫ s) (d+1)
  let ev : N ⊗ L ≅ 𝟙_ X.Modules := whiskerLeftIso N (tensorPowModuleOneIso X L).symm ≪≫
    tensorPowModuleAddIso X L (-1) 1 ≪≫ tensorPowModuleZeroIso X L
  let con := conormalShortComplexX₁ZeroSchemeIso X L t N ev reg s
  let adj : (Scheme.Modules.pullback i).obj K ≅ T ⊗ W :=
    Stacks.Conormal.pullbackExteriorPowerIsoConormalTensor i s d ≪≫ whiskerRightIso con W
  let Q : D.subscheme.Modules := T ⊗ W
  letI iQ : Stacks.Ample.IsInvertibleModule D.subscheme Q :=
    inferInstanceAs (Stacks.Ample.IsInvertibleModule D.subscheme (Scheme.Modules.tensorObj T W))
  have eq : R (pointLineClass K) = pointLineClass T + pointLineClass W :=
    (DelPezzo.CubicPicard.pullbackClass_of_iso i K Q iK iQ adj).trans
      (Stacks.SheafOfModules.picardClass_schemeTensor D.subscheme T W iT iW)
  have ct : R (pointLineClass N) = pointLineClass T :=
    DelPezzo.CubicPicard.pullbackClass_of_iso i N T iN iT (Iso.refl _)
  have cn : pointLineClass N + pointLineClass L = 0 :=
    (Stacks.SheafOfModules.picardClass_schemeTensor X N L iN iL).symm.trans
      ((X.picardClass_eq_zero_iff _ _).2 ⟨ev⟩)
  change pointLineClass W = R (pointLineClass K + pointLineClass L)
  have rel : pointLineClass T + R (pointLineClass L) = 0 := by
    rw [← ct,← map_add,cn,map_zero]
  rw [map_add,eq,add_right_comm,rel,zero_add]

end FanoThreefolds.PanelE.GenusBound.Ratio
