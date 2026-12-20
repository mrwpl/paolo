import FanoThreefolds.NativeGenusBoundWedgeProduct
import StacksFrontier.AlgebraicGeometry.Curves.PlaneCurveGenus

/-! Products on a plane with the cubic polarization. -/

open MvPolynomial Module

universe u v w
namespace FanoThreefolds.PanelE.GenusBound.Products

variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
  {W : Type w} [AddCommGroup W] [Module k W]

abbrev PlaneForms (k : Type u) [Field k] (n : ℕ) := homogeneousSubmodule (Fin 3) k n

theorem sextic_rank [FiniteDimensional k W]
    (μ : V →ₗ[k] V →ₗ[k] W) (R : V →ₗ[k] PlaneForms k 3)
    (S : W →ₗ[k] MvPolynomial (Fin 3) k) (onto : Function.Surjective R)
    (prod : ∀ x y, S (μ x y) = (R x).val * (R y).val) :
    Module.finrank k (LinearMap.ker S) + 28 ≤ Module.finrank k W := by
  have sq : PlaneForms k 3 * PlaneForms k 3 = PlaneForms k 6 := by
    have h := pow_add (PlaneForms k 1) 3 3
    change PlaneForms k 1 ^ 6 = _ at h
    simpa only [PlaneForms, homogeneousSubmodule_one_pow] using h.symm
  have inc : PlaneForms k 6 ≤ LinearMap.range S := by
    rw [← sq]
    refine Submodule.mul_le.mpr fun x hx y hy => ?_
    obtain ⟨a,ha⟩ := onto ⟨x,hx⟩
    obtain ⟨b,hb⟩ := onto ⟨y,hy⟩
    exact ⟨μ a b, by rw [prod,ha,hb]⟩
  have rank := Submodule.finrank_mono inc
  have dim : Module.finrank k (PlaneForms k 6) = 28 := by
    rw [PlaneForms,finrank_homogeneousSubmodule,Fintype.card_fin]; decide
  have total := S.finrank_range_add_finrank_ker
  omega

private noncomputable def timesVariable (k : Type u) [Field k] (i : Fin 3) :
    PlaneForms k 2 →ₗ[k] PlaneForms k 3 where
  toFun x := ⟨MvPolynomial.X i * x.val, (isHomogeneous_X k i).mul
    (show IsHomogeneous x.val 2 from x.property)⟩
  map_add' x y := Subtype.ext (mul_add _ _ _)
  map_smul' r x := Subtype.ext (mul_smul_comm _ _ _)

theorem cubic_product_rank [IsAlgClosed k] [FiniteDimensional k W]
    {μ : V →ₗ[k] V →ₗ[k] W} (prim : ProductIdentity μ)
    (R : V →ₗ[k] PlaneForms k 3) (S : W →ₗ[k] MvPolynomial (Fin 3) k)
    (onto : Function.Surjective R) (prod : ∀ x y, S (μ x y) = (R x).val * (R y).val) :
    35 ≤ Module.finrank k W := by
  letI : Module.Finite k (PlaneForms k 2) :=
    Module.Finite.of_fg (homogeneousSubmodule_fg (Fin 3) k 2)
  have dim : Module.finrank k (PlaneForms k 2) = 6 := by
    rw [PlaneForms,finrank_homogeneousSubmodule,Fintype.card_fin]; decide
  obtain ⟨L,hL⟩ := R.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  let lift (i : Fin 3) := L.comp (timesVariable k i)
  have liftval (i : Fin 3) (x : PlaneForms k 2) :
      (R (lift i x)).val = MvPolynomial.X i * x.val := by
    have h : R (L (timesVariable k i x)) = timesVariable k i x :=
      LinearMap.congr_fun hL _
    exact congrArg Subtype.val h
  have inj : Function.Injective (lift 0) := by
    intro x y e
    apply Subtype.ext
    exact mul_left_cancel₀ (X_ne_zero (0 : Fin 3))
      ((liftval 0 x).symm.trans ((congrArg (fun t => (R t).val) e).trans (liftval 0 y)))
  have sep (x : PlaneForms k 2) (nx : x ≠ 0) :
      lift 1 x ∉ Submodule.span k {lift 0 x} := by
    intro h
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp h
    have hx : x.val ≠ 0 := fun e => nx (Subtype.ext e)
    have eq : C r * MvPolynomial.X (0 : Fin 3) = MvPolynomial.X 1 := by
      apply mul_right_cancel₀ hx
      rw [mul_assoc,← liftval,← liftval]
      have e := (map_smul R r (lift 0 x)).symm.trans (congrArg R hr)
      exact (MvPolynomial.smul_eq_C_mul (R (lift 0 x)).val r).symm.trans (congrArg Subtype.val e)
    have bad := congrArg (aeval (fun i : Fin 3 => if i = 1 then (1 : k) else 0)) eq
    simp at bad
  have hit (x y : PlaneForms k 2) :
      μ (lift 0 x) (lift 1 y) - μ (lift 0 y) (lift 1 x) ∈ LinearMap.ker S := by
    rw [LinearMap.mem_ker,map_sub,prod,prod,liftval,liftval,liftval,liftval]
    ring
  have low := large_product_kernel dim prim (lift 0) (lift 1) inj sep (LinearMap.ker S) hit
  have hi := sextic_rank μ R S onto prod
  omega

end FanoThreefolds.PanelE.GenusBound.Products
