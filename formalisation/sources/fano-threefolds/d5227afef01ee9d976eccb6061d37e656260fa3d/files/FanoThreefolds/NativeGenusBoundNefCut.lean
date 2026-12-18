import FanoThreefolds.NativeGenusBoundAmpleVolume
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.Components
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.ComponentsVanishing
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.PositivityComponents
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.DivisorIntersectionProper

/-! Intersect a nef square with the actual zero scheme of an effective
class, allowing a reducible or nonreduced divisor. -/

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open Stacks.Divisors (divisorSheaf)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Point
open LowGenus Flag

attribute [local instance] recognitionDivisorInvertible
@[instance_reducible] noncomputable local instance nefCutTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X Y Z : Scheme.{u}}

private theorem nef_subscheme_nonneg (s : X ⟶ Spec (.of k)) [IsProper s]
    (vx : IsProjectiveVariety k s) (B : X.Modules) [Stacks.Ample.IsInvertibleModule X B]
    (nef : MMP.Mori.IsNef k s B) (j : Z ⟶ X) [IsClosedImmersion j]
    (dim : topologicalKrullDim Z ≤ 2) :
    0 ≤ intersectionNumber k s j 2 dim (fun _ => B) := by
  have mono {W : Scheme.{u}} (i : W ⟶ X) [IsClosedImmersion i] [IsIntegral W]
      (small : topologicalKrullDim W ≤ 2) :
      0 ≤ intersectionNumber k s i 2 small (fun _ => B) := by
    rcases small.eq_or_lt with he | lt
    · have h := MMP.Mori.sheafSelfIntersectionNumber_nonneg_of_isNef k s vx B nef W i (d := 2) he
      simpa only [MMP.Mori.sheafSelfIntersectionNumber,
        MMP.Mori.Snapper.sheafIntersectionNumber_eq_intersectionNumber] using! h
    · exact (intersectionNumber_eq_zero_of_topologicalKrullDim_lt k s i 2 small lt
        (fun _ => B)).ge
  rcases dim.eq_or_lt with he | lt
  · letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
    letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
    letI : IsNoetherian X := ⟨⟩
    letI : (Stacks.Ample.unitModule Z).IsCoherent :=
      Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k (j ≫ s)
    letI : ((Scheme.Modules.pushforward j).obj (Stacks.Ample.unitModule Z)).IsCoherent :=
      isCoherent_pushforward_of_isClosedImmersion j _
    rw [intersectionNumber_eq_sum_topDimComponents k s j 2 he]
    apply finsum_nonneg
    intro W
    letI := W.2.1
    exact mul_nonneg (sheafMultiplicity_genericPt_pos k s _ W).le
      (mono W.1.subschemeι (topologicalKrullDim_subscheme_le_of_topDimIntegralSubscheme j
        (d := 2) he W))
  · exact (intersectionNumber_eq_zero_of_topologicalKrullDim_lt k s j 2 dim lt
      (fun _ => B)).ge

set_option maxHeartbeats 500000 in
theorem nef_square_effective (s : X ⟶ Spec (.of k)) [IsProper s] [IsIntegral X]
    (vx : IsProjectiveVariety k s) (d : topologicalKrullDim X = 3)
    (a b : X.picardGroup) (pos : 0 < sections s a)
    (nef : MMP.Mori.IsNef k s (picardRep b)) :
    0 ≤ picardIntersection k s (𝟙 X) 3 d.le ![a,b,b] := by
  let M := picardRep a
  let B := picardRep b
  letI im : Stacks.Ample.IsInvertibleModule X M := isInvertible_picardRep a
  letI ib : Stacks.Ample.IsInvertibleModule X B := isInvertible_picardRep b
  have eq : sections s a = (Module.finrank k (globalSectionsOverField k s M) : ℤ) :=
    (congrArg (sections s) (picardClass_picardRep a).symm).trans (sections_global s M im)
  rw [eq] at pos
  letI : Nontrivial (globalSectionsOverField k s M) :=
    Module.nontrivial_of_finrank_pos (R := k) (by omega)
  obtain ⟨x,hx⟩ := exists_ne (0 : globalSectionsOverField k s M)
  let u := Stacks.SheafOfModules.sectionsOfTop M x
  have reg := isRegularSection_of_eval_top_ne_zero M u
    ((Stacks.SheafOfModules.sectionsOfTop_eval_top M x).trans_ne hx)
  let D := AlgebraicGeometry.zeroScheme X M (u.eval (op ⊤))
  letI : Stacks.Divisors.IsEffectiveCartierDivisor D :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X M u).mpr reg
  have small : topologicalKrullDim D.subscheme ≤ 2 :=
    topologicalKrullDim_subscheme_le_of_isEffectiveCartierDivisor_of_isProper k s (𝟙 X) 2 d.le D
  let e : M ≅ divisorSheaf D := invertibleSheafIsoZeroSchemeOfIsRegularSection M u reg
  let L : Fin 3 → X.Modules := ![M,B,B]
  letI hL (i : Fin 3) : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L i) := by
    fin_cases i <;> dsimp [L] <;> infer_instance
  have cut := intersectionNumber_eq_of_isEffectiveCartierDivisor k s (𝟙 X) 2 d.le L D small
    ((Scheme.Modules.pullbackId X).app M ≪≫ e)
  have cls : (fun i => X.picardClass (L i) (hL i)) = ![a,b,b] := by
    funext i
    fin_cases i
    · exact picardClass_picardRep a
    · exact picardClass_picardRep b
    · exact picardClass_picardRep b
  rw [← cls]
  refine (nef_subscheme_nonneg s vx B nef D.subschemeι small).trans_eq (Eq.symm ?_)
  refine (picardIntersection_picardClass k s (𝟙 X) 3 d.le L).trans ?_
  refine Eq.trans (b := intersectionNumber k s D.subschemeι 2 small (fun i => L i.succ))
    (by simpa only [Category.comp_id] using! cut) ?_
  exact intersectionNumber_congr_family k s D.subschemeι 2 small (M := fun _ => B)
    (funext fun i => by fin_cases i <;> rfl)

variable [IsAlgClosed k] [CharZero k]

set_option maxHeartbeats 650000 in
/-- The system vanishing to order four has dimension zero at volume
34 and dimension at most one at volume 36. -/
theorem order_four_bound (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s] [Smooth s]
    (dy : topologicalKrullDim Y = 3) {d : ℤ} (v : AtVolume s dy d)
    (p : Spec (.of k) ⟶ Y) [IsClosedImmersion p] (hp : p ≫ s = 𝟙 _) (nz : p.ker ≠ ⊥)
    [vx : IsProjectiveVariety k (blowUpToBase p.ker ≫ s)] [Smooth (blowUpToBase p.ker ≫ s)]
    (dx : topologicalKrullDim (blowUp p.ker) = 3)
    (amp : letI := PanelG.threefoldAnticanonicalInvertible (blowUpToBase p.ker ≫ s) dx
           Scheme.Modules.IsAmple (blowUp p.ker) (sheafDual (canonicalBundle (blowUpToBase p.ker ≫ s))))
    (e : sheafDual (canonicalBundle (blowUpToBase p.ker ≫ s)) ⊗
      divisorSheaf ((exceptionalIdeal p.ker)^2) ≅
        (Scheme.Modules.pullback (blowUpToBase p.ker)).obj (sheafDual (canonicalBundle s)))
    (pair : d = 34 ∨ d = 36) :
    letI := PanelG.threefoldAnticanonicalInvertible s dy
    2 * sections (blowUpToBase p.ker ≫ s)
      (markedClass p (pointLineClass (sheafDual (canonicalBundle s))) 1 4) ≤ d - 34 := by
  let q := blowUpToBase p.ker ≫ s
  let H := sheafDual (canonicalBundle s)
  letI : Stacks.Ample.IsInvertibleModule Y H := PanelG.threefoldAnticanonicalInvertible s dy
  letI : IsIntegral Y := vy.toIsVariety.toIsIntegral
  letI : IsProper s := isProper_of_isProjectiveMorphism s vy.isProjective
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian s
  letI : MMP.Mori.IsVariety k s := vy.toIsVariety
  letI : SmoothOfRelativeDimension 3 s := MMP.Intersection.smoothOfRelativeDimension_of_isVariety s 3 dy
  letI : IsIntegral (blowUp p.ker) := vx.toIsVariety.toIsIntegral
  letI : IsProper q := isProper_of_isProjectiveMorphism q vx.isProjective
  let h := pointLineClass H
  let a := markedClass p h 1 4
  let b := markedClass p h 1 3
  change 2 * sections q a ≤ d - 34
  have one : sections q a ≤ 1 := by
    by_contra! bad
    have nef : MMP.Mori.IsNef k q (picardRep a) :=
      primitive_transform_nef s dy v p nz dx amp e 4 (show 2 ≤ sections q a by omega)
    have n : 0 ≤ cube q dx (pointLineClass (picardRep a)) := nef_cube q dx _ nef
    have cls : pointLineClass (picardRep a) = a := picardClass_picardRep _
    have val : cube q dx a = (1 : ℤ)^3*d - 4^3 := marked_cube s dy v p hp nz dx 1 4
    rw [cls,val] at n
    norm_num at n
    omega
  by_cases pos : 0 < sections q a
  · have nef : MMP.Mori.IsNef k q (picardRep b) :=
      ample_jet_nef s dy v p hp nz dx amp e 3
        (by rw [show (3+2 : ℕ).choose 3 = 10 by decide]; omega)
    have vol : cube s dy h = d := (class_cube s dy H).trans v.2.2.2
    have val : picardIntersection k q (𝟙 _) 3 dx.le ![a,b,b] =
        1*1*1*cube s dy h - 4*3*3 := point_products s dy p hp nz dx h 1 4 1 3 1 3
    have n := nef_square_effective q vx dx a b pos nef
    rw [val,vol] at n
    omega
  · omega

end FanoThreefolds.PanelE.GenusBound.Point
