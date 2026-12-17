import FanoThreefolds.NativeGenusBoundNefWithFixed
import FanoThreefolds.NativeGenusBoundSurfaceImage
import FanoThreefolds.NativeGenusBoundPointProducts
import FanoThreefolds.PanelEPointResiduals

/-! Apply movable nefness to the transforms of the primitive system at
an original-field point. -/

open AlgebraicGeometry CategoryTheory MonoidalCategory TopologicalSpace
open Stacks.Divisors (IsEffectiveCartierDivisor divisorSheaf picardClass)
open Stacks.Picard (schemePullbackClassHom)
open MMP.Mori (degreeOn IsNef)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Point
open LowGenus Flag

attribute [local instance] recognitionDivisorInvertible
@[instance_reducible] noncomputable local instance transformNefTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {Y X : Scheme.{u}}

noncomputable abbrev markedClass (p : Spec (.of k) ⟶ Y)
    (h : Y.picardGroup) (a b : ℤ) : (blowUp p.ker).picardGroup :=
  a • schemePullbackClassHom (blowUpToBase p.ker) h - b • picardClass (exceptionalIdeal p.ker)

set_option maxHeartbeats 600000 in
/-- On a curve in the exceptional plane the pullback degree is zero,
and the exceptional divisor has negative degree. -/
theorem exceptional_nonnegative [IsLocallyNoetherian Y] (s : Y ⟶ Spec (.of k)) [IsProper s]
    (p : Spec (.of k) ⟶ Y) [IsClosedImmersion p]
    (H : Y.Modules) [hH : Stacks.Ample.IsInvertibleModule Y H]
    (A : (blowUp p.ker).Modules) [Stacks.Ample.IsInvertibleModule _ A]
    (e : A ⊗ divisorSheaf ((exceptionalIdeal p.ker)^2) ≅ (Scheme.Modules.pullback (blowUpToBase p.ker)).obj H)
    (a b : ℤ) (hb : 0 ≤ b)
    (T : (blowUp p.ker).Modules) [Stacks.Ample.IsInvertibleModule _ T]
    (cls : pointLineClass T = markedClass p (pointLineClass H) a b)
    (I : (blowUp p.ker).IdealSheafData) [IsIntegral I.subscheme] (d : topologicalKrullDim I.subscheme = 1)
    (inside : I.support ≤ (exceptionalIdeal p.ker).support) :
    0 ≤ degreeOn k (blowUpToBase p.ker ≫ s) I.subschemeι d.le T := by
  let f := blowUpToBase p.ker
  let q := f ≫ s
  let E := exceptionalIdeal p.ker
  let i := I.subschemeι
  let P := (Scheme.Modules.pullback f).obj H
  let D := divisorSheaf E
  letI : IsProper q := inferInstanceAs (IsProper (blowUpToBase p.ker ≫ s))
  letI : IsEffectiveCartierDivisor E := Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal p.ker
  letI : Stacks.Ample.IsInvertibleModule _ P := isInvertible_pullbackObj f H
  letI : Stacks.Ample.IsInvertibleModule _ D := Stacks.Divisors.isInvertible_divisorSheaf E
  have point : ∃ y : Y, Set.range (i ≫ f) = {y} := by
    let t := Classical.arbitrary (Spec (.of k))
    refine ⟨p t,Set.range_eq_singleton fun x => ?_⟩
    have lifted : i x ∈ (p.ker.comap f).support := inside x.2
    rw [Scheme.IdealSheafData.support_comap] at lifted
    have hit : (i ≫ f) x ∈ (p.ker.support : Set Y) := lifted
    rw [Scheme.Hom.support_ker,p.isClosedEmbedding.isClosed_range.closure_eq] at hit
    obtain ⟨z,hz⟩ := hit
    exact hz.symm.trans (congrArg (fun w => p w) (Subsingleton.elim z t))
  letI : IsProper (i ≫ q) := inferInstanceAs (IsProper (I.subschemeι ≫ q))
  letI : IsProper ((i ≫ f) ≫ s) := by rw [Category.assoc]; exact (inferInstance : IsProper (i ≫ q))
  letI : IsCurve k ((i ≫ f) ≫ s) := (isCurve_iff k ((i ≫ f) ≫ s)).2 ⟨{
    toIsIntegral := inferInstance
    toIsSeparated := IsProper.toIsSeparated (f := (i ≫ f) ≫ s)
    toLocallyOfFiniteType := IsProper.toLocallyOfFiniteType (f := (i ≫ f) ≫ s)
    toQuasiCompact := ⟨fun _ _ hU => ((i ≫ f) ≫ s).isProperMap.isCompact_preimage hU⟩ },d⟩
  have pos : 0 < degreeOn k q i d.le A := residual_double_degree_on_contracted s p.ker H A e i d point
  have zero : degreeOn k q i d.le P = 0 :=
    (MMP.Mori.degreeOn_pullback_eq_degreeOn_comp q s f i rfl d.le H).trans
      (MMP.Mori.degreeOn_eq_zero_of_range_eq_singleton s (i ≫ f) H point)
  have cp : schemePullbackClassHom f (pointLineClass H) = pointLineClass P :=
    DelPezzo.CubicPicard.pullbackClass_of_iso f H P hH inferInstance (Iso.refl _)
  have two : pointLineClass A = (1 : ℤ) • pointLineClass P + (-2 : ℤ) • pointLineClass D := by
    rw [one_smul,neg_smul,← sub_eq_add_neg,← cp]
    exact residual_class f E H A e
  have ht : pointLineClass T = a • pointLineClass P + (-b) • pointLineClass D := by
    rw [neg_smul,← sub_eq_add_neg,← cp]
    exact cls
  have hA := Movable.degree_of_class q i d.le P D A 1 (-2) two
  have hT := Movable.degree_of_class q i d.le P D T a (-b) ht
  rw [hA,zero,mul_zero,zero_add] at pos
  change 0 ≤ degreeOn k q i d.le T
  rw [hT,zero,mul_zero,zero_add]
  exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hb) (by omega)

private theorem nontrivial_of_two (k : Type u) (V : Type*) [Field k] [AddCommGroup V]
    [Module k V] (rank : 2 ≤ Module.finrank k V) : Nontrivial V :=
  Module.nontrivial_of_finrank_pos (R := k) (by omega)

variable [IsAlgClosed k] [CharZero k]

set_option maxHeartbeats 850000 in
/-- If the point blowup is Fano, two independent sections vanishing to
a specified order give nefness at that order. Additional fixed exceptional
multiplicity is allowed. -/
theorem primitive_transform_nef (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s] [Smooth s]
    (dy : topologicalKrullDim Y = 3) {d : ℤ} (v : AtVolume s dy d)
    (p : Spec (.of k) ⟶ Y) [IsClosedImmersion p] (nz : p.ker ≠ ⊥)
    [vx : IsProjectiveVariety k (blowUpToBase p.ker ≫ s)] [Smooth (blowUpToBase p.ker ≫ s)]
    (dx : topologicalKrullDim (blowUp p.ker) = 3)
    (amp : letI := PanelG.threefoldAnticanonicalInvertible (blowUpToBase p.ker ≫ s) dx
           Scheme.Modules.IsAmple (blowUp p.ker) (sheafDual (canonicalBundle (blowUpToBase p.ker ≫ s))))
    (e : sheafDual (canonicalBundle (blowUpToBase p.ker ≫ s)) ⊗
      divisorSheaf ((exceptionalIdeal p.ker)^2) ≅
        (Scheme.Modules.pullback (blowUpToBase p.ker)).obj (sheafDual (canonicalBundle s))) (n : ℕ) :
    letI := PanelG.threefoldAnticanonicalInvertible s dy
    let c := markedClass p (pointLineClass (sheafDual (canonicalBundle s))) 1 n
    2 ≤ sections (blowUpToBase p.ker ≫ s) c → IsNef k (blowUpToBase p.ker ≫ s) (picardRep c) := by
  let f := blowUpToBase p.ker
  let q := f ≫ s
  let E := exceptionalIdeal p.ker
  let H := sheafDual (canonicalBundle s)
  let A := sheafDual (canonicalBundle q)
  letI : IsIntegral Y := vy.toIsVariety.toIsIntegral
  letI : IsProper s := isProper_of_isProjectiveMorphism s vy.isProjective
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian s
  letI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace s
  letI : IsNoetherian Y := ⟨⟩
  letI : IsNormal Y := isNormal_of_isRegular Y (isRegular_of_smooth_over_field s)
  letI : IsProper q := isProper_of_isProjectiveMorphism q vx.isProjective
  letI : IsIntegral (blowUp p.ker) := vx.toIsVariety.toIsIntegral
  letI : IsIso f.c := isIso_c_blowUpToBase_of_isNormal p.ker nz
  letI hH : Stacks.Ample.IsInvertibleModule Y H := PanelG.threefoldAnticanonicalInvertible s dy
  letI : Stacks.Ample.IsInvertibleModule _ A := PanelG.threefoldAnticanonicalInvertible q dx
  let c := markedClass p (pointLineClass H) 1 n
  let M := picardRep c
  letI inv : Stacks.Ample.IsInvertibleModule _ M := isInvertible_picardRep c
  change 2 ≤ sections q c → IsNef k q M
  intro lower
  have cls : pointLineClass M = c := picardClass_picardRep c
  have rank : 2 ≤ Module.finrank k (globalSectionsOverField k q M) := by
    have count : sections q c = (Module.finrank k (globalSectionsOverField k q M) : ℤ) :=
      (congrArg (sections q) cls.symm).trans (sections_global q M inv)
    rw [count] at lower
    exact_mod_cast lower
  letI : Nontrivial (globalSectionsOverField k q M) := nontrivial_of_two k _ rank
  obtain ⟨u,hu⟩ := exists_ne (0 : globalSectionsOverField k q M)
  letI cart : IsEffectiveCartierDivisor E := Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal p.ker
  letI : IsEffectiveCartierDivisor (E ^ n) := Stacks.Divisors.isEffectiveCartierDivisor_pow cart n
  refine Movable.nef_away_from_fixed q dx amp M u hu E.support ?_ ?_
  · intro P hP dim out
    have image := image_off_exceptional s p.ker P.subschemeι dim (by rw [P.range_subschemeι]; exact out)
    let L := (Scheme.Modules.pullback f).obj H
    letI := isInvertible_pullbackObj f H
    have cp : schemePullbackClassHom f (pointLineClass H) = pointLineClass L :=
      DelPezzo.CubicPicard.pullbackClass_of_iso f H L hH inferInstance (Iso.refl _)
    have eq : pointLineClass M + picardClass (E ^ n) = pointLineClass L := by
      rw [cls,← cp,Stacks.Divisors.picardClass_pow]
      change (1 : ℤ) • schemePullbackClassHom f (pointLineClass H) - (n : ℤ) • picardClass E +
        (n : ℤ) • picardClass E = _
      rw [one_smul,sub_add_cancel]
    let D := divisorSheaf (E ^ n)
    let hD := Stacks.Divisors.isInvertible_invertibleSheaf_picard (E ^ n)
    obtain ⟨em⟩ := ((blowUp p.ker).picardClass_eq_iff _ _ _ _).mp
      ((Stacks.SheafOfModules.picardClass_schemeTensor (blowUp p.ker) M D inv hD).trans eq)
    exact residual_meets_surface s dy v f (E ^ n) M em rank P.subschemeι image
  · intro I intI dI inside
    exact exceptional_nonnegative s p H A e 1 n (by omega) M cls I dI inside

end FanoThreefolds.PanelE.GenusBound.Point
