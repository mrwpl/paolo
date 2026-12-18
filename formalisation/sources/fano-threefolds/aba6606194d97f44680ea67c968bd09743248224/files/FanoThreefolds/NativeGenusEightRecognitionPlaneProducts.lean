import FanoThreefolds.NativeGenusBoundCubicProducts
import FanoThreefolds.PanelBLinearSubstitution

open Matrix Module

universe u v w
namespace FanoThreefolds.PanelE.GenusEightRecognition.Adjugate

variable {k : Type u} [Field k] {W : Type v} [AddCommGroup W] [Module k W]

open MvPolynomial GenusBound.Products
variable {V : Type w} [AddCommGroup V] [Module k V]

theorem quartic_rank [FiniteDimensional k W]
    (μ : V →ₗ[k] V →ₗ[k] W) (R : V →ₗ[k] PlaneForms k 2)
    (S : W →ₗ[k] MvPolynomial (Fin 3) k) (onto : Function.Surjective R)
    (prod : ∀ x y, S (μ x y) = (R x).val * (R y).val) :
    Module.finrank k (LinearMap.ker S) + 15 ≤ Module.finrank k W := by
  have sq : PlaneForms k 2 * PlaneForms k 2 = PlaneForms k 4 := by
    have h := pow_add (PlaneForms k 1) 2 2
    change PlaneForms k 1 ^ 4 = _ at h
    simpa only [PlaneForms, homogeneousSubmodule_one_pow] using h.symm
  have inc : PlaneForms k 4 ≤ LinearMap.range S := by
    rw [← sq]
    refine Submodule.mul_le.mpr fun x hx y hy => ?_
    obtain ⟨a,ha⟩ := onto ⟨x,hx⟩
    obtain ⟨b,hb⟩ := onto ⟨y,hy⟩
    exact ⟨μ a b, by rw [prod,ha,hb]⟩
  have rank := Submodule.finrank_mono inc
  have dim : Module.finrank k (PlaneForms k 4) = 15 := by
    rw [PlaneForms,finrank_homogeneousSubmodule,Fintype.card_fin]; decide
  have total := S.finrank_range_add_finrank_ker
  omega


noncomputable def planeLine (k : Type u) [Field k] :
    (Fin 3 → k) ≃ₗ[k] PlaneForms k 1 :=
  (PanelB.LinearSection.variableBasis k 2).equivFun.symm

noncomputable def quadraticProduct (k : Type u) [Field k] :
    (Fin 3 → k) →ₗ[k] (Fin 3 → k) →ₗ[k] PlaneForms k 2 where
  toFun x :=
    { toFun := fun y =>
        ⟨(planeLine k x).val * (planeLine k y).val,
          (show IsHomogeneous (planeLine k x).val 1 from (planeLine k x).property).mul
            (show IsHomogeneous (planeLine k y).val 1 from (planeLine k y).property)⟩
      map_add' := by
        intro y z
        apply Subtype.ext
        change (planeLine k x).val * (planeLine k (y+z)).val = _
        rw [map_add]
        exact mul_add _ _ _
      map_smul' := by
        intro r y
        apply Subtype.ext
        change (planeLine k x).val * (planeLine k (r • y)).val = _
        rw [map_smul]
        exact mul_smul_comm _ _ _ }
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    change (planeLine k (x+y)).val * (planeLine k z).val = _
    rw [map_add]
    exact add_mul _ _ _
  map_smul' := by
    intro r x
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    change (planeLine k (r • x)).val * (planeLine k z).val = _
    rw [map_smul]
    exact smul_mul_assoc _ _ _

theorem quadraticProduct_pair (x y : Fin 3 → k) :
    quadraticProduct k x y = quadraticProduct k y x := Subtype.ext (mul_comm _ _)

theorem quadraticProduct_injective (x : Fin 3 → k) (nx : x ≠ 0) :
    Function.Injective (quadraticProduct k x) := by
  have h : (planeLine k x).val ≠ 0 :=
    fun e => nx ((planeLine k).injective ((Subtype.ext e).trans (map_zero _).symm))
  intro y z e
  apply (planeLine k).injective
  apply Subtype.ext
  exact mul_left_cancel₀ h (congrArg Subtype.val e)

theorem quadraticProduct_generates (P : Submodule k (PlaneForms k 2))
    (inP : ∀ x y, quadraticProduct k x y ∈ P) : P = ⊤ := by
  have pr : PlaneForms k 1 * PlaneForms k 1 = PlaneForms k 2 := by
    have h := pow_add (PlaneForms k 1) 1 1
    change PlaneForms k 1 ^ 2 = _ at h
    simpa only [PlaneForms, homogeneousSubmodule_one_pow] using h.symm
  have hi : PlaneForms k 2 ≤ Submodule.map (PlaneForms k 2).subtype P := by
    refine le_trans (le_of_eq pr.symm) ?_
    refine Submodule.mul_le.mpr fun x hx y hy => ?_
    obtain ⟨a,ha⟩ := (planeLine k).surjective ⟨x,hx⟩
    obtain ⟨b,hb⟩ := (planeLine k).surjective ⟨y,hy⟩
    refine ⟨_,inP a b,?_⟩
    change (planeLine k a).val * (planeLine k b).val = _
    rw [ha,hb]
  apply top_unique
  intro a _
  obtain ⟨b,hb,eq⟩ := hi a.property
  exact (show b = a from Subtype.ext eq) ▸ hb

/-- Lift all products of two linear forms through a bijective quadratic
restriction, without assuming any global normal generation. -/
theorem lift_quadrics [FiniteDimensional k V]
    (R : V →ₗ[k] PlaneForms k 2) (onto : Function.Surjective R)
    (dim : Module.finrank k V = 6) :
    ∃ A : (Fin 3 → k) →ₗ[k] (Fin 3 → k) →ₗ[k] V,
      (∀ x y, R (A x y) = quadraticProduct k x y) ∧
      (∀ x y, A x y = A y x) ∧ (∀ x, x ≠ 0 → Function.Injective (A x)) ∧
      (∀ P : Submodule k V, (∀ x y, A x y ∈ P) → P = ⊤) := by
  letI : Module.Finite k (PlaneForms k 2) :=
    Module.Finite.of_fg (homogeneousSubmodule_fg (Fin 3) k 2)
  have dimq : Module.finrank k (PlaneForms k 2) = 6 := by
    rw [PlaneForms,finrank_homogeneousSubmodule,Fintype.card_fin]; decide
  have inj : Function.Injective R :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (dim.trans dimq.symm)).mpr onto
  let E := LinearEquiv.ofBijective R ⟨inj,onto⟩
  let A : (Fin 3 → k) →ₗ[k] (Fin 3 → k) →ₗ[k] V :=
    (E.symm.toLinearMap.compRight k).comp (quadraticProduct k)
  have eq (x y) : R (A x y) = quadraticProduct k x y :=
    E.apply_symm_apply (quadraticProduct k x y)
  refine ⟨A,eq,fun x y => inj (by rw [eq,eq,quadraticProduct_pair]),?_,?_⟩
  · intro x hx y z h
    exact quadraticProduct_injective x hx ((eq x y).symm.trans ((congrArg R h).trans (eq x z)))
  · intro P span
    have full : P.map R = ⊤ := quadraticProduct_generates _ fun x y => ⟨_,span x y,eq x y⟩
    apply top_unique
    intro v _
    obtain ⟨u,hu,e⟩ := (show R v ∈ P.map R from full.symm ▸ Submodule.mem_top)
    exact (inj e) ▸ hu

end FanoThreefolds.PanelE.GenusEightRecognition.Adjugate
