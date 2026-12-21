import FanoThreefolds.NativeGenusEightRecognitionPlaneProducts
import FanoThreefolds.NativeGenusEightRecognitionTernaryExterior
import FanoThreefolds.NativeGenusEightRecognitionRelationKernel

open Matrix Module

universe u v
namespace FanoThreefolds.PanelE.GenusEightRecognition.Adjugate

variable {k : Type u} [Field k] {W : Type v} [AddCommGroup W] [Module k W]


open GenusBound.Products

set_option maxHeartbeats 950000 in
private theorem dual_frame (a b c : Vec k) :
    let d := (Matrix.of ![a,b,c]).det
    let x := wedge a b
    let y := wedge c b
    let z := wedge c a
    wedge x z = (-d) • a ∧ wedge x y = (-d) • b ∧ wedge y z = (-d) • c ∧
      (Matrix.of ![x,y,z]).det = -(d^2) := by
  intro d x y z
  have cases3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    first
    | funext i
      rcases cases3 i with rfl | rfl | rfl <;> simp [x,y,z,d,wedge,Matrix.det_fin_three] <;> ring
    | simp [x,y,z,d,wedge,Matrix.det_fin_three]; ring

variable {V : Type u} [AddCommGroup V] [Module k V]
    (μ : V →ₗ[k] V →ₗ[k] W) (sym : ∀ x y, μ x y = μ y x)
    (A : Vec k →ₗ[k] Vec k →ₗ[k] V) (sa : ∀ x y, A x y = A y x)

include sym sa in
theorem minors_in_span [IsAlgClosed k] [CharZero k] (P : Submodule k W) (inc : ∀ x y, μ x y ∈ P) :
    LinearMap.range (values (minors μ A)) ≤ P := by
  apply values_bound
  intro u v
  obtain ⟨a,b,rfl⟩ := wedge_surjective u
  obtain ⟨c,d,rfl⟩ := wedge_surjective v
  rw [minors_wedge μ A sym sa]
  exact P.sub_mem (inc _ _) (inc _ _)

include sym sa in
theorem minors_in_kernel [IsAlgClosed k] [CharZero k] (R : V →ₗ[k] PlaneForms k 2)
    (S : W →ₗ[k] MvPolynomial (Fin 3) k)
    (prod : ∀ x y, S (μ x y) = (R x).val * (R y).val)
    (rel : ∀ x y, R (A x y) = quadraticProduct k x y) :
    LinearMap.range (values (minors μ A)) ≤ LinearMap.ker S := by
  apply values_bound
  intro u v
  obtain ⟨a,b,rfl⟩ := wedge_surjective u
  obtain ⟨c,d,rfl⟩ := wedge_surjective v
  rw [LinearMap.mem_ker, minors_wedge μ A sym sa, map_sub,prod,prod,rel,rel,rel,rel]
  change ((planeLine k a).val * (planeLine k c).val) *
      ((planeLine k b).val * (planeLine k d).val) -
    ((planeLine k a).val * (planeLine k d).val) *
      ((planeLine k b).val * (planeLine k c).val) = 0
  ring

theorem generates_of_full_kernel [FiniteDimensional k W]
    (dim : finrank k W = 20)
    (R : V →ₗ[k] PlaneForms k 2) (S : W →ₗ[k] MvPolynomial (Fin 3) k)
    (onto : Function.Surjective R)
    (prod : ∀ x y, S (μ x y) = (R x).val * (R y).val)
    (sz : 5 ≤ finrank k (LinearMap.ker S))
    (P : Submodule k W) (inc : ∀ x y, μ x y ∈ P) (le : LinearMap.ker S ≤ P) : P = ⊤ := by
  let μP : V →ₗ[k] V →ₗ[k] P :=
    { toFun := fun x => (μ x).codRestrict P (inc x)
      map_add' := by intro x y; apply LinearMap.ext; intro z; apply Subtype.ext; exact LinearMap.congr_fun (map_add μ x y) z
      map_smul' := by intro r x; apply LinearMap.ext; intro z; apply Subtype.ext; exact LinearMap.congr_fun (map_smul μ r x) z }
  have lower := quartic_rank μP R (S.comp P.subtype) onto (fun x y => prod x y)
  have rk : finrank k (LinearMap.ker (S.comp P.subtype)) = finrank k (LinearMap.ker S) := by
    rw [LinearMap.ker_comp]
    exact (Submodule.comapSubtypeEquivOfLe le).finrank_eq
  have high := P.finrank_le
  exact Submodule.eq_top_of_finrank_eq (by omega)

variable [IsAlgClosed k] [CharZero k] [FiniteDimensional k W]
include sym sa in
/-- The six quadratic coordinates can be adapted to a three-element basis
of the first jets. Their single relation is the four-index Pfaffian. -/
theorem frame_relation
    (prim : ProductIdentity μ) (cancel : ∀ x, x ≠ 0 → Function.Injective (A x))
    (upper : finrank k (LinearMap.range (values (minors μ A))) ≤ 5) :
    ∃ x y z : Vec k, (Matrix.of ![x,y,z]).det ≠ 0 ∧
      μ (A x x) (A z z) - μ (A x y) (A y z) + μ (A x z) (A y y - A x z) = 0 := by
  obtain ⟨a,b,c,h,eq⟩ := normal_relation (minors μ A) (minors_symm μ A sym sa)
    (minors_avoid μ A prim sym sa cancel) upper
  let d := (Matrix.of ![a,b,c]).det
  let x := wedge a b
  let y := wedge c b
  let z := wedge c a
  obtain ⟨xz,xy,yz,det⟩ := dual_frame a b c
  refine ⟨x,y,z,det.trans_ne (neg_ne_zero.mpr (pow_ne_zero 2 h)),?_⟩
  have f : minors μ A (wedge x z) (wedge x z) = minors μ A (wedge x y) (wedge y z) := by
    rw [xz,xy,yz]
    simp only [map_smul,LinearMap.smul_apply,eq]
  rw [minors_wedge μ A sym sa, minors_wedge μ A sym sa, sa z x] at f
  rw [map_sub]
  have r := sub_eq_zero.mpr f
  refine Eq.trans ?_ r
  abel

include sym in
theorem veronese_products [FiniteDimensional k V]
    (prim : ProductIdentity μ) (r : finrank k V = 6) (d : finrank k W = 20)
    (R : V →ₗ[k] PlaneForms k 2) (S : W →ₗ[k] MvPolynomial (Fin 3) k)
    (onto : Function.Surjective R) (prod : ∀ x y, S (μ x y) = (R x).val * (R y).val) :
    (∀ P : Submodule k W, (∀ x y, μ x y ∈ P) → P = ⊤) ∧
    ∃ A : Vec k →ₗ[k] Vec k →ₗ[k] V,
      (∀ x y, R (A x y) = quadraticProduct k x y) ∧
      (∀ x y, A x y = A y x) ∧
      (∀ P : Submodule k V, (∀ x y, A x y ∈ P) → P = ⊤) ∧
      ∃ x y z : Vec k, (Matrix.of ![x,y,z]).det ≠ 0 ∧
        μ (A x x) (A z z) - μ (A x y) (A y z) + μ (A x z) (A y y - A x z) = 0 := by
  obtain ⟨T,rel,st,cancel,span⟩ := lift_quadrics R onto r
  have inc := minors_in_kernel μ sym T st R S prod rel
  have low := values_rank (minors μ T) (minors_symm μ T sym st)
    (minors_avoid μ T prim sym st cancel)
  have mono := Submodule.finrank_mono inc
  have upper := quartic_rank μ R S onto prod
  refine ⟨?_,T,rel,st,span,frame_relation μ sym T st prim cancel (by omega)⟩
  intro P hP
  have e := Submodule.eq_of_le_of_finrank_le inc (by omega)
  apply generates_of_full_kernel μ d R S onto prod (by omega) P hP
  exact e ▸ minors_in_span μ sym T st P hP

end FanoThreefolds.PanelE.GenusEightRecognition.Adjugate
