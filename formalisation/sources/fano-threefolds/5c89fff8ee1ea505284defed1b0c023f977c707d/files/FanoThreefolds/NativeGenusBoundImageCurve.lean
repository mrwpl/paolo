import FanoThreefolds.NativeGenusBoundImageMembers
import StacksFrontier.AlgebraicGeometry.Picard.CurveDegreeHom
import StacksFrontier.AlgebraicGeometry.Curves.LargeDegreeVanishing
import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.RiemannRoch

/-! Degrees on a twofold hyperplane cut. The lower bound on products
forces the curve to have genus one and the quadratic bound to be sharp. -/

open AlgebraicGeometry CategoryTheory Stacks.Duality
open Stacks.Divisors (IsEffectiveCartierDivisor picardClass)
open Stacks.Picard (schemePullbackClassHom)
open DelPezzo (surfacePicardForm)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Ratio
open Flag Point Conic

attribute [local instance] recognitionDivisorInvertible
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X Y : Scheme.{u}}

private theorem surface_cut_degree (s : X ⟶ Spec (.of k)) [IsProper s]
    (dx : topologicalKrullDim X = 2)
    (C : X.IdealSheafData) [IsEffectiveCartierDivisor C]
    (dc : topologicalKrullDim C.subscheme = 1) (a : X.picardGroup) :
    surfacePicardForm s dx.le a (picardClass C) =
      invertibleCurveDegreeHom k (C.subschemeι ≫ s) dc.le (schemePullbackClassHom C.subschemeι a) := by
  let M := picardRep a
  let N := (Scheme.Modules.pullback C.subschemeι).obj M
  letI iM : Stacks.Ample.IsInvertibleModule X M := isInvertible_picardRep _
  letI iN : Stacks.Ample.IsInvertibleModule C.subscheme N := isInvertible_pullbackObj C.subschemeι M
  let R := schemePullbackClassHom C.subschemeι
  let q := C.subschemeι ≫ s
  letI : IsProper q := properCutProjection s C
  have cm : pointLineClass M = a := picardClass_picardRep _
  have cn : R (pointLineClass M) = pointLineClass N :=
    DelPezzo.CubicPicard.pullbackClass_of_iso C.subschemeι M N iM iN (Iso.refl _)
  have d : surfacePicardForm s dx.le (pointLineClass M) (picardClass C) =
      invertibleCurveDegree k q dc.le N :=
    surface_pair_degree s dx C dc.le M (n := iM)
  have e : invertibleCurveDegreeHom k q dc.le (pointLineClass N) =
      invertibleCurveDegree k q dc.le N :=
    invertibleCurveDegreeHom_picardClass k q dc.le N _
  change surfacePicardForm s dx.le a (picardClass C) = invertibleCurveDegreeHom k q dc.le (R a)
  rw [← cm,cn,d,e]

theorem image_curve_degree (s : X ⟶ Spec (.of k)) [IsProper s]
    (dx : topologicalKrullDim X = 3)
    (D : X.IdealSheafData) [IsEffectiveCartierDivisor D] [IsIntegral D.subscheme]
    (dd : topologicalKrullDim D.subscheme = 2)
    (C : D.subscheme.IdealSheafData) [IsEffectiveCartierDivisor C]
    (dc : topologicalKrullDim C.subscheme = 1)
    (h : X.picardGroup) (cls : picardClass D = h)
    (cut : picardClass C = schemePullbackClassHom D.subschemeι h)
    (a : X.picardGroup) :
    letI := properPairCutProjection s D C
    let q := C.subschemeι ≫ D.subschemeι ≫ s
    picardIntersection k s (𝟙 X) 3 dx.le ![a,h,h] =
      invertibleCurveDegreeHom k q dc.le (schemePullbackClassHom C.subschemeι
        (schemePullbackClassHom D.subschemeι a)) := by
  let r := D.subschemeι ≫ s
  letI : IsProper r := properCutProjection s D
  let R := schemePullbackClassHom D.subschemeι
  let B := surfacePicardForm r dd.le
  have first : picardIntersection k s (𝟙 X) 3 dx.le ![picardClass D,a,h] =
      B (R a) (R h) := integral_cartier_pair s dx D.subschemeι dd D D.ker_subschemeι a h
  rw [cls] at first
  have second := surface_cut_degree r dd C dc (R a)
  rw [cut] at second
  exact (rotate_product s dx h a h).symm.trans (first.trans second)

theorem image_cube_pos [IsIntegral X] (s : X ⟶ Spec (.of k)) [IsProper s]
    (dx : topologicalKrullDim X = 3) (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L]
    (amp : Scheme.Modules.IsAmple X L) :
    let h := pointLineClass L
    0 < picardIntersection k s (𝟙 X) 3 dx.le ![h,h,h] := by
  intro h
  have diag : (![h,h,h] : Fin 3 → X.picardGroup) = fun _ => h := by
    funext j
    fin_cases j <;> rfl
  have vol : picardIntersection k s (𝟙 X) 3 dx.le (fun _ => h) =
      selfIntersectionNumber k s (𝟙 X) 3 dx.le L :=
    picardIntersection_picardClass k s (𝟙 X) 3 dx.le (fun _ => L)
  rw [diag,vol]
  exact selfIntersectionNumber_pos k s (𝟙 X) 3 dx L amp

variable [IsAlgClosed k]

private theorem curve_rank [IsIntegral Y] (q : Y ⟶ Spec (.of k)) [IsProper q]
    (d : topologicalKrullDim Y = 1) (a : Y.picardGroup)
    (pos : 0 < invertibleCurveDegreeHom k q d.le a) (low : (genus q : ℤ) ≤ 1) :
    sections q a = invertibleCurveDegreeHom k q d.le a + 1 - (genus q : ℤ) := by
  letI : IsCurve k q := { toIsIntegral := inferInstance, topologicalKrullDim_eq_one := d }
  letI := fixedConstants_iso q (recognitionConstantRank q)
  let M := picardRep a
  letI iM : Stacks.Ample.IsInvertibleModule Y M := isInvertible_picardRep _
  have cm : pointLineClass M = a := picardClass_picardRep _
  have deg : invertibleCurveDegreeHom k q d.le a = invertibleCurveDegree k q d.le M :=
    (congrArg (invertibleCurveDegreeHom k q d.le) cm.symm).trans
      (invertibleCurveDegreeHom_picardClass k q d.le M _)
  have van := isZero_cohomologyOverField_one_of_two_mul_genus_sub_one_le_invertibleCurveDegree
    k q M iM (show 2 * (genus q : ℤ) - 1 ≤ invertibleCurveDegree k q d.le M by omega)
  letI := ModuleCat.subsingleton_of_isZero van
  have rr := finrank_sub_finrank_eq_invertibleCurveDegree_add_genus k q d.le M
  have dead : Module.finrank k (cohomologyOverField k q M 1) = 0 := Module.finrank_zero_of_subsingleton
  rw [dead,Nat.cast_zero,sub_zero,← deg] at rr
  exact rr

private theorem top_form_count [IsIntegral Y] (q : Y ⟶ Spec (.of k)) [IsProper q]
    [SmoothOfRelativeDimension 1 q] (d : topologicalKrullDim Y = 1) :
    let W := Scheme.Hom.relativeDifferentialForms q 1
    letI := Stacks.Discriminant.isInvertible_relativeDifferentialForms q 1
    sections q (pointLineClass W) = (genus q : ℤ) ∧
      invertibleCurveDegreeHom k q d.le (pointLineClass W) = 2 * (genus q : ℤ) - 2 := by
  intro W
  letI iW : Stacks.Ample.IsInvertibleModule Y W :=
    Stacks.Discriminant.isInvertible_relativeDifferentialForms q 1
  letI : IsCurve k q := { toIsIntegral := inferInstance, topologicalKrullDim_eq_one := d }
  letI := fixedConstants_iso q (recognitionConstantRank q)
  obtain ⟨dual⟩ := Stacks.Duality.nonempty_dualizingSheafOverField_iso_relativeDifferentials q
  let can : W ≅ dualizingSheafOverField q :=
    Scheme.Modules.exteriorPowerOneIsoSelf q.relativeDifferentials ≪≫ dual.symm
  letI w : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 W :=
    Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ iW
  letI iw : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2
      (dualizingSheafOverField q) := Stacks.SheafOfModules.isInvertible_of_iso _ _ can
  letI : Stacks.Ample.IsInvertibleModule Y (dualizingSheafOverField q) := iw.toAlgebraicGeometry
  have deg : invertibleCurveDegree k q d.le W = 2 * (genus q : ℤ) - 2 :=
    (invertibleCurveDegree_eq_of_iso k q d.le can).trans
      (invertibleCurveDegree_dualizingSheafOverField_of_isInvertible k q d.le)
  have rank := dualizing_count q d W can
  exact ⟨by omega,(invertibleCurveDegreeHom_picardClass k q d.le W w).trans deg⟩

/-- Numerical rigidity on the actual final cut. -/
theorem image_curve_equality [IsIntegral Y] (q : Y ⟶ Spec (.of k)) [IsProper q]
    [SmoothOfRelativeDimension 1 q] (d : topologicalKrullDim Y = 1)
    (l a : Y.picardGroup)
    (positive : 0 < invertibleCurveDegreeHom k q d.le l)
    (canon : letI := Stacks.Discriminant.isInvertible_relativeDifferentialForms q 1
      a = pointLineClass (Scheme.Hom.relativeDifferentialForms q 1))
    (m n e : ℤ) (one : m = 2 + sections q l)
    (two : n ≤ 2*m - 1 + sections q ((2 : ℤ) • l))
    (lower : 4*m ≤ n + 5)
    (adj : sections q a ≤ e) (small : e ≤ 1) :
    4*m = n + 5 ∧ 0 < e ∧ invertibleCurveDegreeHom k q d.le a = 0 := by
  letI := Stacks.Discriminant.isInvertible_relativeDifferentialForms q 1
  let W := Scheme.Hom.relativeDifferentialForms q 1
  have h : a = pointLineClass W := canon
  obtain ⟨rank,deg⟩ := top_form_count q d
  have r : sections q a = (genus q : ℤ) := (congrArg (sections q) h).trans rank
  have g : (genus q : ℤ) ≤ 1 := by omega
  have dl : invertibleCurveDegreeHom k q d.le ((2 : ℤ) • l) =
      2 * invertibleCurveDegreeHom k q d.le l := by rw [map_zsmul,smul_eq_mul]
  have h₁ := curve_rank q d l positive g
  have h₂ := curve_rank q d ((2 : ℤ) • l) (by omega) g
  have key : invertibleCurveDegreeHom k q d.le a = 2 * (genus q : ℤ) - 2 :=
    (congrArg (invertibleCurveDegreeHom k q d.le) h).trans deg
  omega

end FanoThreefolds.PanelE.GenusBound.Ratio
