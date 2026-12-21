import FanoThreefolds.NativeGenusEightRecognitionRowCorrection
import FanoThreefolds.NativeGenusEightRecognitionRowLeading
import FanoThreefolds.NativeGenusEightRecognitionHankelFrame
import FanoThreefolds.NativeGenusEightRecognitionVeroneseProducts
import FanoThreefolds.NativeGenusEightRecognitionCompleteRows

open Matrix Module
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)

universe u
namespace FanoThreefolds.PanelE.GenusEightRecognition.Pfaffian

open API20261208.GenusEight GenusBound.Products Adjugate
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k]
    {P : Type u} [AddCommGroup P] [Module k P]
    {Z : Type u} [AddCommGroup Z] [Module k Z]
    {U : Type u} [AddCommGroup U] [Module k U]
    {V : Type u} [AddCommGroup V] [Module k V]
    {W : Type u} [AddCommGroup W] [Module k W]
    {B : Type u} [AddCommGroup B] [Module k B]
    {R : Type u} [CommRing R] [IsDomain R] [Algebra k R]

noncomputable abbrev polynomial {d : ℕ} : PlaneForms k d →ₗ[k] MvPolynomial (Fin 3) k :=
  (polyGrading k 2 d).subtype

private theorem leading_frame
    (E : V →ₗ[k] PlaneForms k 2) (L : U →ₗ[k] PlaneForms k 1) (onto : Function.Surjective L)
    (A : Vec k →ₗ[k] Vec k →ₗ[k] V)
    (rel : ∀ x y, E (A x y) = quadraticProduct k x y)
    (x y z : Vec k) (det : (Matrix.of ![x,y,z]).det ≠ 0) :
    ∃ t : Fin 3 → U, LinearIndependent k (polynomial ∘ L ∘ t) ∧
      polynomial ∘ E ∘ hankel A x y z = leadingMinors (polynomial ∘ L ∘ t) := by
  let d := ![x,y,z]
  choose t ht using fun i => onto (planeLine k (d i))
  have idt : L ∘ t = planeLine k ∘ d := funext ht
  have e : LinearIndependent k (L ∘ t) := by
    rw [idt]
    exact (triple_basis d det).1.map' (planeLine k).toLinearMap
      (LinearMap.ker_eq_bot.mpr (planeLine k).injective)
  have hj : Function.Injective (polynomial (k := k) (d := 1)) := Subtype.val_injective
  refine ⟨t,e.map' polynomial (LinearMap.ker_eq_bot.mpr hj),?_⟩
  funext i
  fin_cases i <;>
    simp [hankel,leadingMinors,ht,rel,d] <;> rfl


set_option maxHeartbeats 1250000 in
set_option maxRecDepth 4096 in
/-- Reconstruct all fifteen sections from the two complete tangent systems,
the restriction and multiplication maps, and the homogeneous prime of the image. -/
theorem reconstruct [CharZero k] [IsAlgClosed k]
    (ν : P →ₗ[k] P →ₗ[k] Z) (div : Division ν)
    (F : P →ₗ[k] R) (G : Z →ₗ[k] R) (iF : Function.Injective F) (inj : Function.Injective G)
    (mul : ∀ a b, G (ν a b) = F a * F b)
    (I : V →ₗ[k] U) (J : U →ₗ[k] P) (ii : Function.Injective I) (ij : Function.Injective J)
    (L : U →ₗ[k] PlaneForms k 1) (li : ∀ v, L (I v) = 0)
    (lo : Function.Surjective L)
    (top : ∀ a b c d e f, ν (J a) (J b) = ν (J c) (J d) - ν (J e) (J f) →
      (L a).val * (L b).val = (L c).val * (L d).val - (L e).val * (L f).val)
    (μ : V →ₗ[k] V →ₗ[k] W) (sym : ∀ a b, μ a b = μ b a) (prim : ProductIdentity μ)
    (dv : finrank k V = 6) (dw : finrank k W = 20)
    (E : V →ₗ[k] PlaneForms k 2) (S : W →ₗ[k] MvPolynomial (Fin 3) k)
    (onto : Function.Surjective E) (prod : ∀ a b, S (μ a b) = (E a).val * (E b).val)
    (φ : MvPolynomial (Fin 6) k →ₐ[k] R)
    (p : Ideal (MvPolynomial (Fin 6) k)) [p.IsPrime]
    (grade : p.IsHomogeneous (polyGrading k 5)) (ht : p.height ≤ 2)
    (linear : ∀ a ∈ p, a.totalDegree ≤ 1 → a = 0)
    (ker : ∀ d (Q : polyGrading k 5 d), φ Q.val = 0 ↔ Q.val ∈ p)
    (f : V ≃ₗ[k] polyGrading k 5 1)
    (ev : ∀ x, F (J (I x)) = φ (f x).val)
    (T : W →ₗ[k] R) (iT : Function.Injective T)
    (tv : ∀ a b, T (μ a b) = F (J (I a)) * F (J (I b)))
    (m : V → U → B) (D : B →ₗ[k] R) (M : B →ₗ[k] MvPolynomial (Fin 3) k)
    (values : ∀ x u, D (m x u) = F (J (I x)) * F (J u))
    (lead : ∀ x u, M (m x u) = (E x).val * (L u).val)
    (divide : (∀ P : Submodule k W, (∀ a b, μ a b ∈ P) → P = ⊤) →
      ∀ b, M b = 0 → ∃ w, T w = D b) :
    ∃ b : Fin 15 → P, Tests k b ∧ ∀ i, TestSlice.quadValues (F ∘ b) i = 0 := by
  letI : FiniteDimensional k V := Module.finite_of_finrank_pos (by omega)
  letI : FiniteDimensional k W := Module.finite_of_finrank_pos (by omega)
  obtain ⟨span,A,rel,sa,full,x,y,z,det,h⟩ := veronese_products μ sym prim dv dw E S onto prod
  let Y := hankel A x y z
  have iy : LinearIndependent k Y := (hankel_basis A sa full x y z det dv).1
  obtain ⟨t,it,tlead⟩ := leading_frame E L lo A rel x y z det
  have r : μ (Y 0) (Y 5) - μ (Y 1) (Y 4) + μ (Y 2) (Y 3) = 0 := h
  have q : pf (F ∘ J ∘ I ∘ Y) = 0 := by
    have eq := congrArg T r
    rw [map_add,map_sub,tv,tv,tv,map_zero] at eq
    exact eq
  have tp (a b) : T (μ a b) = φ (f a).val * φ (f b).val := by rw [tv,ev,ev]
  have correct := correct_values φ p grade ht linear ker μ f T iT tp prim dw span Y iy r
    (F ∘ J ∘ I) ev
  obtain ⟨l,n,hl,hn⟩ := lift_leading_rows m Y t I (F.comp J) T D values
    (polynomial ∘ E) (polynomial.comp L) M lead (divide span) tlead correct
  have skip (v) : (polynomial.comp L) (I v) = 0 := by
    rw [LinearMap.comp_apply,li,map_zero]
  exact complete_rows ν div F G iF inj mul I J ii ij (polynomial.comp L) skip top Y t
    iy it l n q hl hn

end FanoThreefolds.PanelE.GenusEightRecognition.Pfaffian
