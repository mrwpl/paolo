import FanoThreefolds.NativeGenusBoundCurveThreshold
import FanoThreefolds.NativeGenusBoundSquarePair
import FanoThreefolds.NativeGenusBoundNormalizationContradiction
import FanoThreefolds.PanelEPointFiniteBase

/-! Nefness of a pencil without fixed surfaces on a smooth Fano threefold. -/

open AlgebraicGeometry CategoryTheory MonoidalCategory
open MMP.Mori (degreeOn IsNef)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Movable

@[instance_reducible] noncomputable local instance pencilNefTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X C : Scheme.{u}}

private theorem tensor_class_iso (P Q R : X.Modules)
    [Stacks.Ample.IsInvertibleModule X P] [Stacks.Ample.IsInvertibleModule X Q]
    [Stacks.Ample.IsInvertibleModule X R] (h : pointLineClass P + pointLineClass Q = pointLineClass R) :
    Nonempty (P ⊗ Q ≅ R) :=
  (X.picardClass_eq_iff _ _ _ _).mp
    ((Stacks.SheafOfModules.picardClass_schemeTensor X P Q _ _).trans h)

private theorem curve_evaluation (p : X ⟶ Spec (.of k)) [IsProper p]
    (i : C ⟶ X) [IsClosedImmersion i] [IsIntegral C] (d : topologicalKrullDim C ≤ 1) :
    ∃ δ : X.picardGroup →+ ℤ, ∀ (L : X.Modules) (inv : Stacks.Ample.IsInvertibleModule X L),
      letI := inv
      δ (pointLineClass L) = degreeOn k p i d L := by
  let B := picardIntersection k p i 1 d
  refine ⟨(B.toLinearMap (fun _ => 0) 0).toAddMonoidHom,?_⟩
  intro L inv
  letI := inv
  have same : Function.update (fun _ : Fin 1 => (0 : X.picardGroup)) 0 (pointLineClass L) =
      fun _ => pointLineClass L := by
    funext t
    obtain rfl := Subsingleton.elim t 0
    simp
  change B (Function.update (fun _ : Fin 1 => 0) 0 (pointLineClass L)) = _
  rw [same]
  exact (picardIntersection_picardClass k p i 1 d (fun _ => L)).trans
    (intersectionNumber_one_eq_invertibleCurveDegree k p i d L)

/-- A convenient integral representative of any linear combination of two classes. -/
noncomputable def combination (H A : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    [Stacks.Ample.IsInvertibleModule X A] (m n : ℤ) : X.Modules :=
  picardRep (m • pointLineClass H + n • pointLineClass A)

variable (H A : X.Modules) [hH : Stacks.Ample.IsInvertibleModule X H]
    [hA : Stacks.Ample.IsInvertibleModule X A]

theorem inv_combination (m n : ℤ) : Stacks.Ample.IsInvertibleModule X (combination H A m n) :=
  isInvertible_picardRep _

attribute [local instance] inv_combination

theorem combination_class (m n : ℤ) :
    pointLineClass (combination H A m n) = m • pointLineClass H + n • pointLineClass A :=
  picardClass_picardRep _

theorem degree_combination (m n : ℤ) (p : X ⟶ Spec (.of k)) [IsProper p]
    (i : C ⟶ X) [IsClosedImmersion i] [IsIntegral C] (d : topologicalKrullDim C ≤ 1) :
    degreeOn k p i d (combination H A m n) =
      m * degreeOn k p i d H + n * degreeOn k p i d A := by
  obtain ⟨δ,eval⟩ := curve_evaluation p i d
  rw [← eval (combination H A m n) (inv_combination H A m n),combination_class,map_add,map_zsmul,map_zsmul,
    eval H hH,eval A hA,zsmul_eq_mul,zsmul_eq_mul]
  simp only [Int.cast_id]

private theorem shift_two (m n : ℤ) :
    Nonempty (combination H A (m-2) n ⊗ (H ⊗ H) ≅ combination H A m n) := by
  letI := Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ hH
  letI : Stacks.Ample.IsInvertibleModule X (H ⊗ H) :=
    (Stacks.SheafOfModules.isInvertible_tensorSheaf X.presheaf X.ringCatSheaf.2 H H).toAlgebraicGeometry
  have sq : pointLineClass (H ⊗ H) = pointLineClass H + pointLineClass H :=
    Stacks.SheafOfModules.picardClass_schemeTensor X H H _ _
  apply tensor_class_iso
  rw [combination_class,sq,combination_class,sub_smul,two_zsmul]
  have cancel (x y z : X.picardGroup) : (x - y + z) + y = x + z := by
    rw [add_right_comm (x-y) z y,sub_add_cancel]
  exact cancel (m • pointLineClass H) (pointLineClass H + pointLineClass H)
    (n • pointLineClass A)

private theorem nef_arithmetic {a b h e j : ℤ} (ha : 0 < a) (hb : b < 0) (he : 0 < e)
    (cone : b*e ≤ h*a) (lo : 0 ≤ j) (hi : j ≤ 4) :
    0 ≤ (4*a-j)*h + (-4*b)*e := by
  rcases le_total h 0 with neg|pos
  · nlinarith only [cone,mul_nonpos_of_nonneg_of_nonpos lo neg]
  · exact add_nonneg (mul_nonneg (by omega) pos) (mul_nonneg (by omega) he.le)

private theorem nef_twist (p : X ⟶ Spec (.of k)) [IsProper p]
    (amp : Scheme.Modules.IsAmple X A) (a b : ℤ) (ha : 0 < a) (hb : b < 0)
    (cone : ∀ (J : X.IdealSheafData) (_ : IsIntegral J.subscheme) (e : topologicalKrullDim J.subscheme = 1),
      b * degreeOn k p J.subschemeι e.le A ≤ degreeOn k p J.subschemeι e.le H * a)
    (j : ℤ) (lo : 0 ≤ j) (hi : j ≤ 4) :
    IsNef k p (combination H A (4*a-j) (-4*b)) := by
  apply nef_of_ideals
  intro J intJ e
  rw [degree_combination]
  exact nef_arithmetic ha hb (ample_degree_positive p A amp J intJ e) (cone J intJ e) lo hi

variable [IsAlgClosed k] [CharZero k]

set_option maxHeartbeats 550000 in
theorem nef_vanishing (p : X ⟶ Spec (.of k)) [vx : IsProjectiveVariety k p] [Smooth p]
    (dx : topologicalKrullDim X = 3)
    (amp : letI := PanelG.threefoldAnticanonicalInvertible p dx
           Scheme.Modules.IsAmple X (sheafDual (canonicalBundle p)))
    (L : X.Modules) [hL : Stacks.Ample.IsInvertibleModule X L]
    (nef : IsNef k p L) (q : ℕ) (hq : 0 < q) :
    Subsingleton (cohomologyOverField k p L q) := by
  let K := canonicalBundle p
  let B := sheafDual K
  letI : MMP.Mori.IsVariety k p := vx.toIsVariety
  letI : SmoothOfRelativeDimension 3 p := MMP.Intersection.smoothOfRelativeDimension_of_isVariety p 3 dx
  letI : Stacks.Ample.IsInvertibleModule X K := Stacks.Discriminant.isInvertible_relativeDifferentialForms p 3
  letI : Stacks.Ample.IsInvertibleModule X B := PanelG.threefoldAnticanonicalInvertible p dx
  letI : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 K :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ K).2
      (Stacks.Discriminant.isInvertible_relativeDifferentialForms p 3)
  let eval : B ⊗ K ≅ SheafOfModules.unit X.ringCatSheaf :=
    @asIso _ _ _ _ (Stacks.SheafOfModules.evaluation X.presheaf X.ringCatSheaf.2 K)
      (Stacks.SheafOfModules.Invertible.isIso_evaluation X.presheaf X.ringCatSheaf.2 K)
  have zero : pointLineClass B + pointLineClass K = 0 :=
    (Stacks.SheafOfModules.picardClass_schemeTensor X B K _ _).symm.trans
      ((X.picardClass_eq_zero_iff _ _).2 ⟨eval⟩)
  let T := picardRep (pointLineClass B + pointLineClass L)
  letI : Stacks.Ample.IsInvertibleModule X T := isInvertible_picardRep _
  have sum : pointLineClass T = pointLineClass B + pointLineClass L := picardClass_picardRep _
  have pos := pointAmpleNef p B L T amp nef sum
  have e : Nonempty (K ⊗ T ≅ L) := tensor_class_iso K T L (by
    rw [sum,← add_assoc,add_comm (pointLineClass K),zero,zero_add])
  exact recognitionCanonicalTwistVanishing p dx T
    ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X T).mp pos) e.some q hq

set_option maxHeartbeats 900000 in
/-- Any pencil with no fixed surface on a smooth projective Fano threefold
over an algebraically closed field of characteristic zero is nef. -/
theorem pencil_nef (p : X ⟶ Spec (.of k)) [vx : IsProjectiveVariety k p] [Smooth p]
    (dx : topologicalKrullDim X = 3)
    (amp : letI := PanelG.threefoldAnticanonicalInvertible p dx
           Scheme.Modules.IsAmple X (sheafDual (canonicalBundle p)))
    (T : X.Modules) [Stacks.Ample.IsInvertibleModule X T] (u v : Γ(T, ⊤)) (nz : u ≠ 0)
    (dim : topologicalKrullDim ((zeroScheme X T u ⊔ zeroScheme X T v).support : Set X) ≤ 1) :
    IsNef k p T := by
  by_contra bad
  letI : IsProper p := isProper_of_isProjectiveMorphism p vx.isProjective
  letI : IsIntegral X := vx.toIsVariety.toIsIntegral
  let B := sheafDual (canonicalBundle p)
  letI : Stacks.Ample.IsInvertibleModule X B := PanelG.threefoldAnticanonicalInvertible p dx
  obtain ⟨I,intI,d,neg,cone⟩ := negative_minimum p T u v dim B amp bad
  let a := degreeOn k p I.subschemeι d.le B
  let b := degreeOn k p I.subschemeι d.le T
  have pos : 0 < a := ample_degree_positive p B amp I intI d
  have nef := nef_twist T B p amp a b pos neg cone
  let N := combination T B (4*a) (-4*b)
  let M := combination T B (4*a-2) (-4*b)
  let R := combination T B (4*a-4) (-4*b)
  letI : Stacks.Ample.IsInvertibleModule X N := inv_combination T B _ _
  letI : Stacks.Ample.IsInvertibleModule X M := inv_combination T B _ _
  letI : Stacks.Ample.IsInvertibleModule X R := inv_combination T B _ _
  have vn := nef_vanishing p dx amp N (by simpa only [sub_zero] using nef 0 (by decide) (by decide)) 1 (by decide)
  have vm := nef_vanishing p dx amp M (nef 2 (by decide) (by decide)) 2 (by decide)
  have vr := nef_vanishing p dx amp R (nef 4 (by decide) (by decide)) 3 (by decide)
  have e : Nonempty (M ⊗ (T ⊗ T) ≅ N) := shift_two T B (4*a) (-4*b)
  have f : Nonempty (R ⊗ (T ⊗ T) ≅ M) := by
    have iso := shift_two T B (4*a-2) (-4*b)
    rw [show 4*a-2-2 = 4*a-4 by omega] at iso
    exact iso
  have zero : degreeOn k p I.subschemeι d.le N = 0 := by
    unfold N
    rw [degree_combination]
    change 4*a*b + (-4*b)*a = 0
    ring
  have van := h1_squared_pair p dx T u v nz dim N M R e.some f.some vn vm vr I
    (negative_in_base p T u v (I := I) ⟨intI,d,neg⟩)
  have thick : topologicalKrullDim (I ^ 2).subscheme ≤ 1 := by
    rw [← topologicalKrullDim_support_eq,Scheme.IdealSheafData.support_pow _ 2 (by decide),
      topologicalKrullDim_support_eq]
    exact d.le
  exact neg.not_ge (nonnegative_of_neighbourhood p dx amp T u v dim N (I ^ 2).subschemeι
    thick van I d (Scheme.IdealSheafData.ker_subschemeι _).le zero)

end FanoThreefolds.PanelE.GenusBound.Movable
