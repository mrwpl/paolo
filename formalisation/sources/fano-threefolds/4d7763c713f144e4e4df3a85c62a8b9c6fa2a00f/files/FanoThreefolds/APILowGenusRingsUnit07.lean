import FanoThreefolds.APILowGenusRingsUnit06
import Mathlib.RingTheory.GradedAlgebra.RingHom

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open Stacks.GradedSections (sectionRing)
open Stacks.TensorPowers (natTensorPow)
open AlgebraicGeometry.GenusOne (gradingK)
open FanoThreefolds.PanelG.RegularCut

universe u
namespace FanoThreefolds.PanelE.API20261207
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
  Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory Stacks.SectionRingGeometric.schemeBraidedCategory
  Stacks.SectionRingGeometric.schemePreadditive Stacks.SectionRingGeometric.schemeTensorRightAdditive
  Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections.sectionAlgebra
  Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections.globalSectionsModule

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem pairSurjective {k : Type*} [Field k] (U V T : Type*)
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup T] [Module k U] [Module k V] [Module k T]
    [Module.Finite k U] [Module.Finite k V] [Module.Finite k T] (l : U × V →ₗ[k] T)
    (dim : Module.finrank k T = Module.finrank k U + Module.finrank k V)
    (zero : ∀ p, l p = 0 → p = 0) : Function.Surjective l := by
  have inj : Function.Injective l :=
    (LinearMap.ker_eq_bot (R := k) (R₂ := k) (M := U × V) (M₂ := T) (f := l)).mp
      (LinearMap.ker_eq_bot'.mpr zero)
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (K := k) (V := U × V)
    (V₂ := T) (f := l) (Module.finrank_prod.trans dim.symm)).mp inj

private abbrev onGrade {k R S : Type*} [Field k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] (G : ℕ → Submodule k R) (H : ℕ → Submodule k S)
    (φ : R →ₐ[k] S) (graded : ∀ n (a : G n), φ a.val ∈ H n) (n : ℕ) : G n →ₗ[k] H n :=
  (φ.toLinearMap.comp (G n).subtype).codRestrict (H n) (graded n)

private theorem gradedQuadraticGenerator {k R S : Type*} [Field k] [CharZero k]
    [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    (G : ℕ → Submodule k R) (H : ℕ → Submodule k S) [GradedAlgebra G] [GradedAlgebra H]
    (φ : R →ₐ[k] S) (graded : ∀ n (a : G n), φ a.val ∈ H n) {w : ℕ}
    (finite : ∀ n, Module.Finite k (H n))
    (small : ∀ n < w, Module.finrank k (LinearMap.range (onGrade G H φ graded n)) = Module.finrank k (H n))
    (split : ∀ m, Module.finrank k (H (w+m)) =
      Module.finrank k (LinearMap.range (onGrade G H φ graded (w+m))) +
      Module.finrank k (LinearMap.range (onGrade G H φ graded m)))
    (nz : 0 < Module.finrank k (LinearMap.range (onGrade G H φ graded 0)))
    (desc : ∀ {m} (y : H w) (a : G (w+m)) (b : G m),
      φ b.val ≠ 0 → y.val * φ b.val = φ a.val → ∃ c : G w, y.val = φ c.val) :
    ∃ (z : H w) (F : G (w+w)), z.val ^ 2 = φ F.val ∧
      (∀ a b : R, z.val * φ b = φ a → φ b = 0) ∧
      ∀ n (t : H n), ∃ a b : R, t.val = φ a + z.val * φ b := by
  classical
  let B (n : ℕ) := LinearMap.range (onGrade G H φ graded n)
  letI (n : ℕ) : Module.Finite k (H n) := finite n
  have proper : B w ≠ ⊤ := by
    intro eq
    have h := split 0
    change Module.finrank k (H (w+0)) = Module.finrank k (B (w+0)) + Module.finrank k (B 0) at h
    rw [Nat.add_zero,eq,finrank_top] at h
    change 0 < Module.finrank k (B 0) at nz
    exact nz.ne' (left_eq_add.mp h)
  obtain ⟨y,hy⟩ : ∃ y : H w, y ∉ B w := SetLike.exists_notMem_of_ne_top (B w) proper
  have independent (t : H w) (out : t ∉ B w) {m} (a : G (w+m)) (b : G m)
      (eq : t.val * φ b.val = φ a.val) : φ b.val = 0 := by
    by_contra ne
    obtain ⟨c,hc⟩ := desc t a b ne eq
    exact out ⟨c,Subtype.ext hc.symm⟩
  have both (m : ℕ) (v : H (w+m)) : ∃ (a : G (w+m)) (b : G m), v.val = φ a.val + y.val * φ b.val := by
    let l : B (w+m) × B m →ₗ[k] H (w+m) := {
      toFun := fun p => ⟨p.1.val.val + y.val * p.2.val.val, (H _).add_mem p.1.val.2 (SetLike.mul_mem_graded y.2 p.2.val.2)⟩
      map_add' := fun p q => Subtype.ext (by
        change (p.1.val.val + q.1.val.val) + y.val * (p.2.val.val + q.2.val.val) =
          (p.1.val.val + y.val * p.2.val.val) + (q.1.val.val + y.val * q.2.val.val)
        rw [mul_add]; abel)
      map_smul' := fun c p => Subtype.ext (by
        change c • p.1.val.val + y.val * (c • p.2.val.val) = c • (p.1.val.val + y.val * p.2.val.val)
        rw [mul_smul_comm, smul_add]) }
    letI (r : ℕ) : AddCommGroup (B r) := Submodule.addCommGroup (R := k) (M := H r) (B r)
    letI (r : ℕ) : Module.Finite k (B r) :=
      FiniteDimensional.of_injective (B r).subtype (B r).injective_subtype
    have onto : Function.Surjective l := by
      apply pairSurjective (B (w+m)) (B m) (H (w+m)) l (split m)
      rintro ⟨⟨x,a,rfl⟩,⟨t,b,rfl⟩⟩ eq
      have hz : φ a.val + y.val * φ b.val = 0 := congrArg Subtype.val eq
      have hneg : y.val * φ b.val = φ (-a).val := by
        change _ = φ (-a.val)
        rw [map_neg]; linear_combination hz
      have bz := independent y hy (-a) b hneg
      rw [bz,mul_zero,add_zero] at hz
      exact Prod.ext (Subtype.ext (Subtype.ext hz)) (Subtype.ext (Subtype.ext bz))
    obtain ⟨⟨⟨x,a,rfl⟩,⟨t,b,rfl⟩⟩,he⟩ := onto v
    exact ⟨a,b,congrArg Subtype.val he.symm⟩
  obtain ⟨a,b,square⟩ := both w ⟨y.val*y.val,SetLike.mul_mem_graded y.2 y.2⟩
  let c : G w := (2 : k)⁻¹ • b
  let z := y - onGrade G H φ graded w c
  have half : φ b.val = 2 * φ c.val := by
    have h : (2 : k) • c = b := by simp [c,smul_smul]
    have h' : c + c = b := by simpa only [two_smul] using h
    calc
      φ b.val = φ (c.val + c.val) := congrArg (fun v : G w => φ v.val) h'.symm
      _ = 2 * φ c.val := by rw [map_add,two_mul]
  let cc : G (w+w) := ⟨c.val*c.val,SetLike.mul_mem_graded c.2 c.2⟩
  have zo : z ∉ B w := by
    intro hz
    have h := (B w).add_mem hz (show onGrade G H φ graded w c ∈ B w from ⟨c,rfl⟩)
    exact hy (by simpa only [z,sub_add_cancel] using h)
  refine ⟨z,a+cc,?_,?_,?_⟩
  · change (y.val-φ c.val)^2 = φ (a.val+c.val*c.val)
    rw [map_add,map_mul]
    change y.val*y.val = φ a.val + y.val * φ b.val at square
    rw [half] at square
    linear_combination square
  · intro a b eq
    let f : GradedRingHom G H := ⟨φ.toRingHom,fun hx => graded _ ⟨_,hx⟩⟩
    have van (m : ℕ) : (DirectSum.decompose H (φ b) m).val = 0 := by
      have key := congrArg (fun x => (DirectSum.decompose H x (w+m)).val) eq
      change (DirectSum.decompose H (z.val * φ b) (w+m)).val =
        (DirectSum.decompose H (φ a) (w+m)).val at key
      rw [DirectSum.coe_decompose_mul_add_of_left_mem H z.2] at key
      have commute (s : R) (n : ℕ) :
          φ (DirectSum.decompose G s n).val = (DirectSum.decompose H (φ s) n).val := f.map_directSumDecompose
      rw [← commute b, ← commute a] at key
      exact (commute b m).symm.trans (independent z zo _ _ key)
    rw [← DirectSum.sum_support_decompose H (φ b)]
    exact Finset.sum_eq_zero fun m _ => van m
  · intro n t
    by_cases h : n < w
    · obtain ⟨a,ha⟩ := LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (small n h)) t
      exact ⟨a.val,0,by simp only [map_zero,mul_zero,add_zero]; exact congrArg Subtype.val ha.symm⟩
    · obtain ⟨m,rfl⟩ : ∃ m, n = w+m := ⟨n-w,by omega⟩
      obtain ⟨a,b,eq⟩ := both m t
      refine ⟨a.val+c.val*b.val,b.val,?_⟩
      change t.val = φ _ + (y.val-φ c.val)*φ b.val
      rw [eq,map_add,map_mul]; ring

variable {k : Type u} [Field k] [CharZero k] {N : ℕ} {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {A : X.Modules} [Stacks.Ample.IsInvertibleModule X A]
  {j : X ⟶ AlgebraicGeometry.Proj (polyGrading k N)}
  {φ : MvPolynomial (Fin (N+1)) k →ₐ[k] sectionRing A}
  {E : ∀ n : ℕ, cutTwist j (n : ℤ) ≅ natTensorPow A n}
  (ev : EvaluatesForms A j φ E)

/-- The two summands in the projection formula give a basis `1,y` over the
image of the polynomial base ring. Completing the square preserves that basis. -/
theorem quadratic_section_generator {w : ℕ}
    (finite : ∀ n, Module.Finite k (gradingK A k n))
    (small : ∀ n < w, Module.finrank k (LinearMap.range (formToGrade ev n)) = Module.finrank k (gradingK A k n))
    (split : ∀ m, Module.finrank k (gradingK A k (w+m)) =
      Module.finrank k (LinearMap.range (formToGrade ev (w+m))) + Module.finrank k (LinearMap.range (formToGrade ev m)))
    (nz : 0 < Module.finrank k (LinearMap.range (formToGrade ev 0)))
    (desc : ∀ {m} (y : gradingK A k w) (a : polyGrading k N (w+m)) (b : polyGrading k N m),
      φ b.val ≠ 0 → y.val * φ b.val = φ a.val → ∃ c : polyGrading k N w, y.val = φ c.val) :
    ∃ (z : gradingK A k w) (F : polyGrading k N (w+w)), z.val ^ 2 = φ F.val ∧
      (∀ (a b : MvPolynomial (Fin (N+1)) k), z.val * φ b = φ a → φ b = 0) ∧
      ∀ n (t : gradingK A k n), ∃ a b : MvPolynomial (Fin (N+1)) k, t.val = φ a + z.val * φ b := by
  exact gradedQuadraticGenerator (polyGrading k N) (gradingK A k) φ
    (fun n a => (formToGrade ev n a).property) finite small split nz desc

end
end FanoThreefolds.PanelE.API20261207

