import FanoThreefolds.NativeGenusBoundRationalLoss
import FanoThreefolds.NativeGenusBoundDomainConic
import FanoThreefolds.NativeGenusBoundConicBundle
import StacksFrontier.AlgebraicGeometry.Picard.CurveDegreeHom
import MMP.AlgebraicGeometry.Intersection.CurveDegreeProjection
import DelPezzo.CubicLinesPicardClasses

/-! Measure the anticanonical class of the image on the conic
lying in the domain. The degree of the map onto its image is kept
in both projection formulas. -/

open AlgebraicGeometry CategoryTheory Module
open Stacks.Picard (schemePullbackClassHom)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open MMP.Mori (degreeOn)
open FanoThreefolds.PanelG.RegularCut (cutTwist)
open FanoThreefolds.PanelB.DegreeBound.HighDegree (markingConic_integral)

universe u v w
namespace FanoThreefolds.PanelE.GenusBound.Ratio
open Conic
noncomputable section

attribute [local instance] recognitionDivisorInvertible
attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
attribute [local instance] PanelG.RegularCut.cutTwistInvertible PanelG.RegularCut.cutBaseInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {C X Y Z : Scheme.{u}}
    {m n : ℕ} {V : Type v} [AddCommGroup V] [Module k V]
    {W : Type w} [AddCommGroup W] [Module k W]

/-- Only the dimension and the degree are needed as hypotheses
on an integral centre. -/
def SmallCurves (q : Z ⟶ Spec (.of k)) [IsProjectiveVariety k q] [Smooth q]
    (dz : topologicalKrullDim Z = 3) (L : Z.Modules) [Stacks.Ample.IsInvertibleModule Z L] : Prop :=
  ∀ (D : Z.IdealSheafData) [IsIntegral D.subscheme] [IsProper (D.subschemeι ≫ q)]
    (d : topologicalKrullDim D.subscheme = 1) (e : ℕ), 1 ≤ e → e ≤ 2 →
    degreeOn k q D.subschemeι d.le L = (e : ℤ) → CurveEstimates q dz L D d e

theorem critical_small_curves [FiniteDimensional k V] [FiniteDimensional k W]
    (s : Y ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s] (dy : topologicalKrullDim Y = 3)
    (μ : V →ₗ[k] V →ₗ[k] W) (real : Realized s dy μ) (crit : Critical μ)
    (b : Basis (Fin (m+1)) k V) (j : Z ⟶ AlgebraicGeometry.Proj (polyGrading k m))
    [IsClosedImmersion j] [IsProjectiveVariety k (j ≫ projToSpecCoeff k m)]
    [Smooth (j ≫ projToSpecCoeff k m)] (dz : topologicalKrullDim Z = 3)
    (products : ∀ l, ChartProducts μ b j l) :
    SmallCurves (j ≫ projToSpecCoeff k m) dz (cutTwist j 1) := by
  intro D _ _ d e pos small deg
  obtain ⟨zero,smooth⟩ := small_curve_rational (j ≫ projToSpecCoeff k m) D.subschemeι
    (cutTwist j 1) (imageLinear b j) (imageLinear_full b j) d e pos small deg
  letI := smooth
  exact image_curve_estimates s dy μ real crit b j dz products D d zero e pos small deg

private theorem conic_factor {d : ℕ} {e : ℤ} (prod : (d : ℤ) * e = 2) :
    0 < (d : ℤ) ∧ 0 < e ∧ e ≤ 2 := by
  have hd : 0 < (d : ℤ) := by
    by_contra h
    have zero : (d : ℤ) = 0 := by omega
    rw [zero,zero_mul] at prod
    omega
  have he : 0 < e := pos_of_mul_pos_right (by omega : 0 < (d : ℤ) * e) hd.le
  have h := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ d by omega) he.le
  rw [one_mul,prod] at h
  exact ⟨hd,he,h⟩

set_option maxHeartbeats 550000 in
/-- In either degree of the image curve the anticanonical degree
of the original parametrization is strictly greater than two. -/
theorem conic_anticanonical (q : Z ⟶ Spec (.of k)) [vz : IsProjectiveVariety k q] [Smooth q]
    (dz : topologicalKrullDim Z = 3) (L : Z.Modules) [Stacks.Ample.IsInvertibleModule Z L]
    (curves : SmallCurves q dz L)
    (φ : C ⟶ Z) [IsIntegral C] [IsProper (φ ≫ q)] (d : topologicalKrullDim C = 1)
    (deg : degreeOn k q φ d.le L = 2) :
    letI := PanelG.threefoldAnticanonicalInvertible q dz
    2 < degreeOn k q φ d.le (sheafDual (canonicalBundle q)) := by
  let A : Z.Modules := sheafDual (canonicalBundle q)
  letI : Stacks.Ample.IsInvertibleModule Z A := PanelG.threefoldAnticanonicalInvertible q dz
  letI : IsProper q := isProper_of_isProjectiveMorphism q vz.isProjective
  letI : IsCurve k (φ ≫ q) := (isCurve_iff k (φ ≫ q)).mpr ⟨{
    toIsIntegral := inferInstance
    toIsSeparated := IsProper.toIsSeparated (f := φ ≫ q)
    toLocallyOfFiniteType := IsProper.toLocallyOfFiniteType (f := φ ≫ q)
    toQuasiCompact := ⟨fun _ _ hU => (φ ≫ q).isProperMap.isCompact_preimage hU⟩ },d⟩
  have nc : ¬ ∃ z, Set.range φ = {z} := by
    intro pt
    have h : (2 : ℤ) = 0 := deg.symm.trans (MMP.Mori.degreeOn_eq_zero_of_range_eq_singleton q φ L pt)
    exact (by decide : (2 : ℤ) ≠ 0) h
  letI : IsProper φ := IsProper.of_comp φ q
  letI proper : IsProper φ.toImage := Stacks.Chow.isProper_toImage φ
  letI : LocallyOfFiniteType φ.toImage := proper.toLocallyOfFiniteType
  letI : IsProper (φ.imageι ≫ q) := isProper_imageι_comp φ q
  letI : IsCurve k (φ.imageι ≫ q) := MMP.Mori.isCurve_imageι_comp q φ nc
  letI : IsIntegral φ.image := (isCurve_iff k (φ.imageι ≫ q)).mp inferInstance |>.1.toIsIntegral
  have dim : topologicalKrullDim φ.image = 1 := IsCurve.topologicalKrullDim_eq_one (f := φ.imageι ≫ q)
  let e := degreeOn k q φ.imageι dim.le L
  have eq : (degreeOver φ.toImage : ℤ) * e = 2 :=
    (MMP.Mori.degreeOn_eq_degreeOver_mul q φ L nc).symm.trans deg
  obtain ⟨hd,hp,hs⟩ := conic_factor eq
  have test : CurveEstimates q dz L φ.ker dim e.toNat :=
    curves φ.ker dim e.toNat (by omega) (by omega) (Int.toNat_of_nonneg hp.le).symm
  have gt : e < degreeOn k q φ.imageι dim.le A := by
    have h : (e.toNat : ℤ) + 1 ≤ degreeOn k q φ.imageι dim.le A := test.1
    omega
  exact eq.ge.trans_lt ((mul_lt_mul_of_pos_left gt hd).trans_eq
    (MMP.Mori.degreeOn_eq_degreeOver_mul q φ A nc).symm)

private theorem degree_along (q : Z ⟶ Spec (.of k)) (g : X ⟶ Z) (f : C ⟶ X)
    [IsProper ((f ≫ g) ≫ q)] (d : topologicalKrullDim C ≤ 1)
    (L : Z.Modules) [Stacks.Ample.IsInvertibleModule Z L] :
    invertibleCurveDegreeHom k ((f ≫ g) ≫ q) d
      (schemePullbackClassHom f (schemePullbackClassHom g (pointLineClass L))) =
    degreeOn k q (f ≫ g) d L := by
  let P := (Scheme.Modules.pullback g).obj L
  let B := (Scheme.Modules.pullback (f ≫ g)).obj L
  letI : Stacks.Ample.IsInvertibleModule X P := isInvertible_pullbackObj g L
  letI : Stacks.Ample.IsInvertibleModule C B := isInvertible_pullbackObj (f ≫ g) L
  have first : schemePullbackClassHom g (pointLineClass L) = pointLineClass P :=
    DelPezzo.CubicPicard.pullbackClass_of_iso g L P _ _ (Iso.refl _)
  have second : schemePullbackClassHom f (pointLineClass P) = pointLineClass B :=
    DelPezzo.CubicPicard.pullbackClass_of_iso f P B _ _ ((Scheme.Modules.pullbackComp f g).app L)
  rw [first,second]
  exact invertibleCurveDegreeHom_picardClass k ((f ≫ g) ≫ q) d B _

private theorem degree_functional (q : Z ⟶ Spec (.of k)) (g : X ⟶ Z) (f : C ⟶ X)
    [IsProper ((f ≫ g) ≫ q)] (d : topologicalKrullDim C ≤ 1)
    (L A : Z.Modules) [Stacks.Ample.IsInvertibleModule Z L] [Stacks.Ample.IsInvertibleModule Z A]
    (l : Z.picardGroup →+ ℤ)
    (acts : ∀ a, schemePullbackClassHom g a = l a • schemePullbackClassHom g (pointLineClass L)) :
    degreeOn k q (f ≫ g) d A = l (pointLineClass A) * degreeOn k q (f ≫ g) d L := by
  let δ := (invertibleCurveDegreeHom k ((f ≫ g) ≫ q) d).comp (schemePullbackClassHom f)
  have eq := congrArg δ (acts (pointLineClass A))
  rw [map_zsmul,zsmul_eq_mul,Int.cast_id] at eq
  exact (degree_along q g f d A).symm.trans
    (eq.trans (congrArg (l (pointLineClass A) * ·) (degree_along q g f d L)))

set_option maxHeartbeats 450000 in
/-- On a conic of the original system the integral functional must
take a value at least two on the anticanonical class of the image. -/
theorem image_anticanonical_bound (q : Z ⟶ Spec (.of k)) [IsProjectiveVariety k q] [Smooth q]
    (dz : topologicalKrullDim Z = 3) (L : Z.Modules) [Stacks.Ample.IsInvertibleModule Z L]
    (curves : SmallCurves q dz L) (g : X ⟶ Z) (f : (standard k).subscheme ⟶ X)
    (overk : f ≫ g ≫ q = (standard k).subschemeι ≫ projToSpecCoeff k 2)
    (pol : (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj L) ≅
        cutTwist (standard k).subschemeι 1)
    (l : Z.picardGroup →+ ℤ)
    (acts : ∀ a, schemePullbackClassHom g a = l a • schemePullbackClassHom g (pointLineClass L)) :
    letI := PanelG.threefoldAnticanonicalInvertible q dz
    2 ≤ l (pointLineClass (sheafDual (canonicalBundle q))) := by
  let A : Z.Modules := sheafDual (canonicalBundle q)
  letI : Stacks.Ample.IsInvertibleModule Z A := PanelG.threefoldAnticanonicalInvertible q dz
  letI : IsIntegral (standard k).subscheme := markingConic_integral k
  let r := (standard k).subschemeι ≫ projToSpecCoeff k 2
  letI : IsProper r := inferInstanceAs (IsProper ((standard k).subschemeι ≫ projToSpecCoeff k 2))
  have face : (f ≫ g) ≫ q = r := (Category.assoc f g q).trans overk
  letI : IsProper ((f ≫ g) ≫ q) := face.symm ▸ (inferInstance : IsProper r)
  have e := ((Scheme.Modules.pullbackComp f g).app L).symm ≪≫ pol
  have deg : degreeOn k q (f ≫ g) (standard_dim k).le L = 2 :=
    (invertibleCurveDegree_eq_of_iso k ((f ≫ g) ≫ q) (standard_dim k).le e).trans
      ((MMP.Mori.invertibleCurveDegree_congr_structure face (standard_dim k).le _).trans
        (standard_degree k))
  have bound : 2 < degreeOn k q (f ≫ g) (standard_dim k).le A :=
    conic_anticanonical q dz L curves (f ≫ g) (standard_dim k) deg
  have eq := degree_functional q g f (standard_dim k).le L A l acts
  rw [eq,deg] at bound
  change 2 ≤ l (pointLineClass A)
  omega

end
end FanoThreefolds.PanelE.GenusBound.Ratio
