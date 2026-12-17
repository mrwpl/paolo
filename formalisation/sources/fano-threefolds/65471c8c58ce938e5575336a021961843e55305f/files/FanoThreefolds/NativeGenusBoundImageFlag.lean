import FanoThreefolds.NativeGenusBoundConicCost
import FanoThreefolds.NativeGenusBoundConicSections
import FanoThreefolds.RecognitionSectionsCohomology

/-! Two hyperplane cuts on a smooth polarized threefold with H¹ of the
structure sheaf zero. Both vanishing statements on the first cut come
from adjacent ambient twists. No positivity of the canonical inverse is
used here. -/

open AlgebraicGeometry CategoryTheory MonoidalCategory
open Stacks.Divisors (IsEffectiveCartierDivisor picardClass)
open Stacks.Picard (schemePullbackClassHom)
open scoped Stacks.SmallDerivedModel

universe u
namespace FanoThreefolds.PanelE.GenusBound.Ratio
open Flag Point Conic

attribute [local instance] recognitionDivisorInvertible
@[instance_reducible] noncomputable local instance imageFlagTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X : Scheme.{u}}

theorem image_canonical_inv (s : X ⟶ Spec (.of k)) [v : IsProjectiveVariety k s] [Smooth s]
    (dx : topologicalKrullDim X = 3) : Stacks.Ample.IsInvertibleModule X (canonicalBundle s) := by
  letI := v.toIsVariety
  letI := MMP.Intersection.smoothOfRelativeDimension_of_isVariety s 3 dx
  exact Stacks.Discriminant.isInvertible_relativeDifferentialForms s 3

theorem image_canonical_class (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dx : topologicalKrullDim X = 3) :
    letI := image_canonical_inv s dx
    letI := PanelG.threefoldAnticanonicalInvertible s dx
    pointLineClass (canonicalBundle s) = -pointLineClass (sheafDual (canonicalBundle s)) := by
  let K := canonicalBundle s
  let A := sheafDual K
  letI := image_canonical_inv s dx
  letI := PanelG.threefoldAnticanonicalInvertible s dx
  letI : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 K :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 (image_canonical_inv s dx)
  let e : A ⊗ K ≅ SheafOfModules.unit X.ringCatSheaf :=
    @asIso _ _ _ _ (Stacks.SheafOfModules.evaluation X.presheaf X.ringCatSheaf.2 K)
      (Stacks.SheafOfModules.Invertible.isIso_evaluation X.presheaf X.ringCatSheaf.2 K)
  have eq : pointLineClass A + pointLineClass K = 0 :=
    (Stacks.SheafOfModules.picardClass_schemeTensor X A K _ _).symm.trans
      ((X.picardClass_eq_zero_iff _ _).2 ⟨e⟩)
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans eq)

set_option maxHeartbeats 450000 in
private theorem canonical_h2 (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dx : topologicalKrullDim X = 3)
    (zero : Subsingleton (cohomologyOverField k s (SheafOfModules.unit X.ringCatSheaf) 1)) :
    Subsingleton (cohomologyOverField k s (canonicalBundle s) 2) := by
  let O : X.Modules := SheafOfModules.unit X.ringCatSheaf
  letI : Stacks.Ample.IsInvertibleModule X O :=
    (Stacks.SheafOfModules.isInvertible_unit X.presheaf X.ringCatIsSheaf).toAlgebraicGeometry
  let e : O ≅ sheafDual O :=
    Stacks.SheafOfModules.Invertible.tensorInverseIsoDualSheaf X.presheaf X.ringCatSheaf.2
      O O (λ_ O)
  have v : Subsingleton (cohomologyOverField k s (sheafDual O) 1) :=
    (cohomologyOverFieldIso k s e 1).toLinearEquiv.toEquiv.subsingleton_congr.mp zero
  have d := (Stacks.Duality.cohomologyOverFieldLinearEquivDerivedCohomologyOverField
    k s (sheafDual O) 1).toEquiv.subsingleton_congr.mp v
  have dual := (MMP.Mori.subsingleton_dual_iff_subsingleton_exteriorPower_tensor s
    ((MMP.Mori.isSmoothScheme_iff s).2 inferInstance) 3 dx O (1 : ℤ)).mp d
  let T : X.Modules := canonicalBundle s ⊗ O
  have t : Subsingleton (cohomologyOverField k s T 2) :=
    (Stacks.Duality.cohomologyOverFieldLinearEquivDerivedCohomologyOverField
      k s T 2).toEquiv.subsingleton_congr.mpr dual
  let f : T ≅ canonicalBundle s := ρ_ (canonicalBundle s)
  exact (cohomologyOverFieldIso k s f 2).toLinearEquiv.toEquiv.subsingleton_congr.mp t

private theorem vanish_class (s : X ⟶ Spec (.of k)) (i : ℕ)
    (L : X.Modules) [inv : Stacks.Ample.IsInvertibleModule X L]
    (a : X.picardGroup) (eq : pointLineClass L = a)
    (v : Subsingleton (cohomologyOverField k s L i)) :
    Subsingleton (cohomologyOverField k s (picardRep a) i) := by
  subst a
  exact (cohomologyOverFieldIso k s
    (nonempty_picardRep_picardClass_iso L inv).some i).toLinearEquiv.toEquiv.subsingleton_congr.mpr v

set_option maxHeartbeats 500000 in
private theorem ambient_vanishing [CharZero k]
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s] (dx : topologicalKrullDim X = 3)
    (L : X.Modules) [iL : Stacks.Ample.IsInvertibleModule X L]
    (amp : Scheme.Modules.IsAmple X L)
    (zero : Subsingleton (cohomologyOverField k s (SheafOfModules.unit X.ringCatSheaf) 1)) :
    letI := PanelG.threefoldAnticanonicalInvertible s dx
    let h := pointLineClass L
    let a := pointLineClass (sheafDual (canonicalBundle s))
    Subsingleton (cohomologyOverField k s (picardRep (0 : X.picardGroup)) 1) ∧
    Subsingleton (cohomologyOverField k s (picardRep (-h)) 2) ∧
    Subsingleton (cohomologyOverField k s (picardRep (h-a)) 1) ∧
    Subsingleton (cohomologyOverField k s (picardRep (-a)) 2) := by
  intro h a
  letI := image_canonical_inv s dx
  letI := PanelG.threefoldAnticanonicalInvertible s dx
  let K : X.Modules := canonicalBundle s
  have kcls : pointLineClass K = -a := image_canonical_class s dx
  have ample := (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X L).mp amp
  let O := picardRep (0 : X.picardGroup)
  let e : O ≅ SheafOfModules.unit X.ringCatSheaf :=
    ((X.picardClass_eq_zero_iff O (isInvertible_picardRep (0 : X.picardGroup))).mp
      (picardClass_picardRep (0 : X.picardGroup))).some
  refine ⟨(cohomologyOverFieldIso k s e 1).toLinearEquiv.toEquiv.subsingleton_congr.mpr zero,?_,?_,
    vanish_class s 2 K (-a) kcls (canonical_h2 s dx zero)⟩
  · let N := picardRep (-h)
    letI iN : Stacks.Ample.IsInvertibleModule X N := isInvertible_picardRep _
    let ev : L ⊗ N ≅ SheafOfModules.unit X.ringCatSheaf :=
      ((X.picardClass_eq_zero_iff _ _).mp
        ((Stacks.SheafOfModules.picardClass_schemeTensor X L N iL iN).trans
          ((congrArg (h + ·) (picardClass_picardRep (-h))).trans (add_neg_cancel h)))).some
    let b : N ≅ sheafDual L :=
      Stacks.SheafOfModules.Invertible.tensorInverseIsoDualSheaf X.presheaf X.ringCatSheaf.2 L N ev
    exact recognitionNegativeCohomology s dx L ample b 2 (by decide)
  · let T : X.Modules := K ⊗ L
    letI : Stacks.Ample.IsInvertibleModule X T :=
      inferInstanceAs (Stacks.Ample.IsInvertibleModule X (Scheme.Modules.tensorObj K L))
    have cls : pointLineClass T = h-a := by
      refine (Stacks.SheafOfModules.picardClass_schemeTensor X K L (image_canonical_inv s dx) iL).trans ?_
      change pointLineClass K + h = h-a
      rw [kcls,add_comm,sub_eq_add_neg]
    exact vanish_class s 1 T _ cls
      (recognitionCanonicalTwistVanishing s dx L ample (Iso.refl T) 1 (by decide))

private theorem sum_cut (s : X ⟶ Spec (.of k)) [IsProper s]
    (D : X.IdealSheafData) [IsEffectiveCartierDivisor D] (h : X.picardGroup)
    (cls : picardClass D = h) (a : X.picardGroup)
    (v : Subsingleton (cohomologyOverField k s (picardRep a) 1)) :
    sections s (a+h) = sections s a +
      sections (D.subschemeι ≫ s) (schemePullbackClassHom D.subschemeι (a+h)) := by
  have e : a+h-picardClass D = a := by rw [cls,add_sub_cancel_right]
  have f := exact_subtract_cartier s D (a+h) (by rw [e]; exact v)
  rwa [e] at f

private theorem one_cut [IsAlgClosed k] [IsIntegral X] (s : X ⟶ Spec (.of k)) [IsProper s]
    (D : X.IdealSheafData) [IsEffectiveCartierDivisor D] (h : X.picardGroup)
    (cls : picardClass D = h)
    (v : Subsingleton (cohomologyOverField k s (picardRep (0 : X.picardGroup)) 1)) :
    sections s h = 1 + sections (D.subschemeι ≫ s) (schemePullbackClassHom D.subschemeι h) := by
  have e := sum_cut s D h cls 0 v
  rwa [zero_add,constant_sections s] at e

private theorem two_cut (s : X ⟶ Spec (.of k)) [IsProper s]
    (D : X.IdealSheafData) [IsEffectiveCartierDivisor D] (h : X.picardGroup)
    (cls : picardClass D = h) :
    sections s ((2 : ℤ) • h) ≤ sections s h +
      sections (D.subschemeι ≫ s) ((2 : ℤ) • schemePullbackClassHom D.subschemeι h) := by
  have e := subtract_cartier s D ((2 : ℤ) • h)
  have a : (2 : ℤ) • h - picardClass D = h := by rw [cls,two_zsmul,add_sub_cancel_right]
  rwa [a,map_zsmul] at e

private theorem sections_nonneg (s : X ⟶ Spec (.of k)) (x : X.picardGroup) : 0 ≤ sections s x :=
  Int.natCast_nonneg _

private theorem adjoint_cuts (s : X ⟶ Spec (.of k)) [IsProper s]
    (D : X.IdealSheafData) [IsEffectiveCartierDivisor D] (h : X.picardGroup)
    (cls : picardClass D = h)
    (C : D.subscheme.IdealSheafData) [IsEffectiveCartierDivisor C]
    (c : picardClass C = schemePullbackClassHom D.subschemeι h)
    (a : X.picardGroup)
    (v : Subsingleton (cohomologyOverField k s (picardRep (h-a)) 1))
    (w : Subsingleton (cohomologyOverField k s (picardRep (-a)) 2)) :
    let R := schemePullbackClassHom D.subschemeι
    let P := schemePullbackClassHom C.subschemeι
    let b := (2 : ℤ) • h - a
    sections (C.subschemeι ≫ D.subschemeι ≫ s) (P (R b)) ≤ sections s b := by
  intro R P b
  let q := D.subschemeι ≫ s
  letI : IsProper q := properCutProjection s D
  have eq : h-a-picardClass D = -a := by rw [cls,sub_right_comm,sub_self,zero_sub]
  have van := restriction_h1 s D (h-a) v (by rw [eq]; exact w)
  have add : h-a+h = b := by unfold b; rw [two_zsmul,sub_add_eq_add_sub]
  have ra : R (h-a) + R h = R b := (map_add R _ _).symm.trans (congrArg R add)
  have e : sections s (h-a+h) = sections s (h-a) + sections q (R (h-a+h)) :=
    sum_cut s D h cls (h-a) v
  have f : sections q (R (h-a) + R h) = sections q (R (h-a)) +
      sections (C.subschemeι ≫ q) (P (R (h-a) + R h)) :=
    sum_cut q C (R h) c (R (h-a)) van
  rw [add] at e
  rw [ra] at f
  have s0 := sections_nonneg s (h-a)
  have q0 := sections_nonneg q (R (h-a))
  change sections (C.subschemeι ≫ q) (P (R b)) ≤ sections s b
  omega

set_option maxHeartbeats 500000 in
/-- Restriction to the complete intersection curve cuts the linear
rank twice, bounds the quadratic rank, and surjects on adjoint sections. -/
theorem image_flag_ranks [IsAlgClosed k] [CharZero k]
    (s : X ⟶ Spec (.of k)) [vx : IsProjectiveVariety k s] [Smooth s]
    (dx : topologicalKrullDim X = 3)
    (L : X.Modules) [iL : Stacks.Ample.IsInvertibleModule X L]
    (amp : Scheme.Modules.IsAmple X L)
    (zero : Subsingleton (cohomologyOverField k s (SheafOfModules.unit X.ringCatSheaf) 1))
    (D : X.IdealSheafData) [IsEffectiveCartierDivisor D] [IsIntegral D.subscheme]
    (cls : picardClass D = pointLineClass L)
    (C : D.subscheme.IdealSheafData) [IsEffectiveCartierDivisor C]
    (c : picardClass C = schemePullbackClassHom D.subschemeι (pointLineClass L)) :
    letI := PanelG.threefoldAnticanonicalInvertible s dx
    let h := pointLineClass L
    let R := schemePullbackClassHom D.subschemeι
    let P := schemePullbackClassHom C.subschemeι
    let q := C.subschemeι ≫ D.subschemeι ≫ s
    let b := (2 : ℤ) • h - pointLineClass (sheafDual (canonicalBundle s))
    sections s h = 2 + sections q (P (R h)) ∧
    sections s ((2 : ℤ) • h) ≤ 2 * sections s h - 1 + sections q ((2 : ℤ) • P (R h)) ∧
    sections q (P (R b)) ≤ sections s b := by
  intro h R P q b
  letI : IsIntegral X := vx.toIsVariety.toIsIntegral
  letI : IsProper s := isProper_of_isProjectiveMorphism s vx.isProjective
  let r := D.subschemeι ≫ s
  letI : IsProper r := properCutProjection s D
  letI := PanelG.threefoldAnticanonicalInvertible s dx
  obtain ⟨v,w,va,wa⟩ := ambient_vanishing s dx L amp zero
  refine ⟨?_,?_,adjoint_cuts s D h cls C c _ va wa⟩
  · have van := restriction_h1 s D 0 v (by rw [zero_sub,cls]; exact w)
    rw [map_zero] at van
    have m : sections s h = 1 + sections r (R h) := one_cut s D h cls v
    have n : sections r (R h) = 1 + sections q (P (R h)) := one_cut r C (R h) c van
    omega
  · have m : sections s h = 1 + sections r (R h) := one_cut s D h cls v
    have p : sections s ((2 : ℤ) • h) ≤ sections s h + sections r ((2 : ℤ) • R h) :=
      two_cut s D h cls
    have t : sections r ((2 : ℤ) • R h) ≤ sections r (R h) + sections q ((2 : ℤ) • P (R h)) :=
      two_cut r C (R h) c
    omega

end FanoThreefolds.PanelE.GenusBound.Ratio
