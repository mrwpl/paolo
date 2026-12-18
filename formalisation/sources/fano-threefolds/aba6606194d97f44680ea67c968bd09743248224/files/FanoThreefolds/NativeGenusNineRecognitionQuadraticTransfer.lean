import FanoThreefolds.NativeGenusBoundCubicProducts
import FanoThreefolds.PanelBLinearSubstitution

open MvPolynomial Module
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open FanoThreefolds.PanelB.LinearSection

universe u v w t
namespace FanoThreefolds.PanelE.GenusNineRecognition
open GenusBound.Products

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k] {n : ℕ}
  {A : Type v} [CommRing A] [Algebra k A]
  {D : Type w} [CommRing D] [Algebra k D]
  {W : Type t} [AddCommGroup W] [Module k W]

noncomputable def onForms (r : One k n →ₗ[k] A) : MvPolynomial (Fin (n+1)) k →ₐ[k] A :=
  aeval (fun i => r (variableForm k n i))

theorem onForms_val (r : One k n →ₗ[k] A) (x : One k n) :
    onForms r x.val = r x := by
  have h : (onForms r).toLinearMap.comp (One k n).subtype = r := by
    apply (variableBasis k n).ext
    intro i
    rw [variableBasis_apply]
    exact aeval_X _ i
  exact LinearMap.congr_fun h x

/-- Two readings of products through the same vector space of sections
give compatible evaluations on every quadratic polynomial. -/
theorem read_quadratic (φ : MvPolynomial (Fin (n+1)) k →ₐ[k] A)
    (ψ : MvPolynomial (Fin (n+1)) k →ₐ[k] D) (T : W →ₗ[k] A) (S : W →ₗ[k] D)
    (prod : ∀ x y : One k n, ∃ w, T w = φ x.val * φ y.val ∧ S w = ψ x.val * ψ y.val)
    (F : polyGrading k n 2) :
    ∃ w, T w = φ F.val ∧ S w = ψ F.val := by
  let P := φ.toLinearMap.prod ψ.toLinearMap
  let Q := T.prod S
  have inc : polyGrading k n 2 ≤ (LinearMap.range Q).comap P := by
    change homogeneousSubmodule (Fin (n+1)) k 2 ≤ _
    rw [← homogeneousSubmodule_one_pow,pow_two]
    refine Submodule.mul_le.mpr fun x hx y hy => ?_
    obtain ⟨w,ht,hs⟩ := prod ⟨x,hx⟩ ⟨y,hy⟩
    refine ⟨w,Prod.ext ?_ ?_⟩
    · exact ht.trans (map_mul φ x y).symm
    · exact hs.trans (map_mul ψ x y).symm
  obtain ⟨w,he⟩ := inc F.property
  exact ⟨w,congrArg Prod.fst he,congrArg Prod.snd he⟩

theorem leading_equation (φ : MvPolynomial (Fin (n+1)) k →ₐ[k] A)
    (r : One k n →ₗ[k] D) (T : W →ₗ[k] A) (S : W →ₗ[k] D) (inj : Function.Injective T)
    (prod : ∀ x y : One k n, ∃ w, T w = φ x.val * φ y.val ∧ S w = r x * r y)
    (F : polyGrading k n 2) (van : φ F.val = 0) : onForms r F.val = 0 := by
  have mul (x y : One k n) : ∃ w, T w = φ x.val * φ y.val ∧
      S w = onForms r x.val * onForms r y.val := by
    rw [onForms_val,onForms_val]
    exact prod x y
  obtain ⟨w,ht,hs⟩ := read_quadratic φ (onForms r) T S mul F
  have h : w = 0 := inj (ht.trans (van.trans (map_zero T).symm))
  exact hs.symm.trans ((congrArg S h).trans (map_zero S))

noncomputable def quadOnPlane (r : One k 6 →ₗ[k] PlaneForms k 2) :
    polyGrading k 6 2 →ₗ[k] MvPolynomial (Fin 3) k :=
  (onForms ((PlaneForms k 2).subtype.comp r)).toLinearMap.comp (polyGrading k 6 2).subtype

theorem quadOnPlane_dim (r : One k 6 →ₗ[k] PlaneForms k 2) (onto : Function.Surjective r) :
    finrank k (LinearMap.ker (quadOnPlane r)) ≤ 13 := by
  letI : Module.Finite k (polyGrading k 6 2) :=
    Module.Finite.of_fg (homogeneousSubmodule_fg (Fin 7) k 2)
  have sq : PlaneForms k 2 * PlaneForms k 2 = PlaneForms k 4 := by
    have h := pow_add (PlaneForms k 1) 2 2
    change PlaneForms k 1 ^ 4 = _ at h
    simpa only [PlaneForms, homogeneousSubmodule_one_pow] using h.symm
  have inc : PlaneForms k 4 ≤ LinearMap.range (quadOnPlane r) := by
    rw [← sq]
    refine Submodule.mul_le.mpr fun x hx y hy => ?_
    obtain ⟨a,ha⟩ := onto ⟨x,hx⟩
    obtain ⟨b,hb⟩ := onto ⟨y,hy⟩
    have ab : IsHomogeneous (a.val * b.val) 2 :=
      (show IsHomogeneous a.val 1 from a.property).mul
        (show IsHomogeneous b.val 1 from b.property)
    refine ⟨⟨a.val*b.val,ab⟩,?_⟩
    change onForms ((PlaneForms k 2).subtype.comp r) (a.val*b.val) = x*y
    rw [map_mul,onForms_val,onForms_val]
    change (r a).val * (r b).val = x*y
    rw [ha,hb]
  have rank := Submodule.finrank_mono inc
  have dim : finrank k (PlaneForms k 4) = 15 := by
    rw [PlaneForms,finrank_homogeneousSubmodule,Fintype.card_fin]; decide
  have all : finrank k (polyGrading k 6 2) = 28 := by
    change finrank k (homogeneousSubmodule (Fin 7) k 2) = 28
    rw [finrank_homogeneousSubmodule,Fintype.card_fin]; decide
  have total := (quadOnPlane r).finrank_range_add_finrank_ker
  omega

end FanoThreefolds.PanelE.GenusNineRecognition
