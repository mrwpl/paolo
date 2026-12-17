import FanoThreefolds.NativeGenusEightRecognitionRowLift
import FanoThreefolds.NativeGenusEightRecognitionQuadraticRange
import FanoThreefolds.NativeGenusEightRecognitionLinearTests

open MvPolynomial Module
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)

universe u v w z
namespace FanoThreefolds.PanelE.GenusEightRecognition.Pfaffian

open GenusBound.Products

attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type u} [Field k] {R : Type v} [CommRing R] [Algebra k R]
    {V : Type w} [AddCommGroup V] [Module k V]
    {W : Type z} [AddCommGroup W] [Module k W]

theorem front_map (φ : MvPolynomial (Fin 6) k →ₐ[k] R)
    (y : Fin 6 → MvPolynomial (Fin 6) k) (x : Fin 4 → MvPolynomial (Fin 6) k) :
    (fun i => φ (front y x i)) = front (φ ∘ y) (φ ∘ x) := by
  funext i
  fin_cases i <;> simp [front]

theorem back_map (φ : MvPolynomial (Fin 6) k →ₐ[k] R)
    (y : Fin 6 → MvPolynomial (Fin 6) k) (x : Fin 4 → MvPolynomial (Fin 6) k) :
    (fun i => φ (back y x i)) = back (φ ∘ y) (φ ∘ x) := by
  funext i
  fin_cases i <;> simp [back]

private theorem pf_nonzero (y : Fin 6 → V) (ind : LinearIndependent k y)
    (f : V ≃ₗ[k] polyGrading k 5 1) :
    pf (fun i => (f (y i)).val) ≠ 0 := by
  obtain ⟨l,hl⟩ := basis_tests ind ![1,0,0,0,0,1]
  obtain ⟨φ,h⟩ := linear_evaluation (m := 5) (l.comp f.symm.toLinearMap)
  have ev (i) : φ (f (y i)).val = ![(1 : k),0,0,0,0,1] i := by
    rw [h]
    change l (f.symm (f (y i))) = _
    rw [f.symm_apply_apply, hl]
  intro zero
  have e := congrArg φ zero
  simp [pf,ev] at e

private theorem back_degree (y : Fin 6 → MvPolynomial (Fin 6) k)
    (hy : ∀ i, (y i).IsHomogeneous 1) (G : Fin 4 → MvPolynomial (Fin 6) k)
    (hg : ∀ i, (G i).IsHomogeneous 2) (i : Fin 4) :
    (back y G i).IsHomogeneous 3 := by
  have h (a b c : Fin 4) (r s t : Fin 6) :
      (G a*y r - G b*y s + G c*y t).IsHomogeneous 3 :=
    (((hg a).mul (hy r)).sub ((hg b).mul (hy s))).add ((hg c).mul (hy t))
  fin_cases i
  · exact h 2 1 0 0 1 2
  · exact h 3 1 0 0 3 4
  · exact h 3 2 0 1 3 5
  · exact h 3 2 1 2 4 5

/- A compatible cubic syzygy on the actual tangent image lifts to a
correction by four honest linear forms. -/
set_option maxHeartbeats 800000 in
theorem correct_values [IsAlgClosed k] [CharZero k] [FiniteDimensional k W]
    (φ : MvPolynomial (Fin 6) k →ₐ[k] R)
    (p : Ideal (MvPolynomial (Fin 6) k)) [p.IsPrime]
    (grade : p.IsHomogeneous (polyGrading k 5)) (ht : p.height ≤ 2)
    (linear : ∀ a ∈ p, a.totalDegree ≤ 1 → a = 0)
    (ker : ∀ d (Q : polyGrading k 5 d), φ Q.val = 0 ↔ Q.val ∈ p)
    (μ : V →ₗ[k] V →ₗ[k] W) (f : V ≃ₗ[k] polyGrading k 5 1)
    (T : W →ₗ[k] R) (inj : Function.Injective T)
    (prod : ∀ x y, T (μ x y) = φ (f x).val * φ (f y).val)
    (prim : ProductIdentity μ) (dim : finrank k W = 20)
    (span : ∀ P : Submodule k W, (∀ x y, μ x y ∈ P) → P = ⊤)
    (y : Fin 6 → V) (ind : LinearIndependent k y)
    (rel : μ (y 0) (y 5) - μ (y 1) (y 4) + μ (y 2) (y 3) = 0)
    (eval : V → R) (ev : ∀ x, eval x = φ (f x).val) :
    ∀ t : Fin 4 → R, (∀ i, ∃ w, T w = front (eval ∘ y) t i) →
      ∃ L : Fin 4 → V, front (eval ∘ y) (t - eval ∘ L) = 0 := by
  let Y (i) := (f (y i)).val
  have hy (i) : (Y i).IsHomogeneous 1 := (f (y i)).property
  have Yeq : φ ∘ Y = eval ∘ y := funext fun i => (ev (y i)).symm
  have hz : pf (eval ∘ y) = 0 := by
    have r := congrArg T rel
    rw [map_add,map_sub,prod,prod,prod,map_zero] at r
    simpa only [pf,Function.comp_apply,ev] using r
  let Q : polyGrading k 5 2 :=
    ⟨pf Y,(((hy 0).mul (hy 5)).sub ((hy 1).mul (hy 4))).add ((hy 2).mul (hy 3))⟩
  have q0 : φ Q.val = 0 := by
    change φ (pf Y) = 0
    rw [← Yeq] at hz
    simpa only [pf,map_add,map_sub,map_mul,Function.comp_apply] using hz
  have nq : Q.val ≠ 0 := pf_nonzero y ind f
  obtain ⟨liftQ,rank⟩ := quadratic_range φ μ f T inj prod dim span
  have low := only_quadric φ rank p grade linear (ker 2) Q nq q0
  have high := high_rank φ μ f T inj prod prim Q nq q0
  obtain ⟨domain,factorial⟩ := QuadricFactorial.quotient_ufd_of_not_sum_two_products (n := 5) Q high
  letI : IsDomain (MvPolynomial (Fin 6) k ⧸ Ideal.span {pf Y}) := domain
  letI : UniqueFactorizationMonoid (MvPolynomial (Fin 6) k ⧸ Ideal.span {pf Y}) := factorial
  intro t hd
  choose w hw using hd
  choose S hS using fun i => liftQ (w i)
  let G (i) := (S i).val
  have hg (i) : (G i).IsHomogeneous 2 := (S i).property
  have geq : φ ∘ G = front (eval ∘ y) t := funext fun i => (hS i).trans (hw i)
  have mem (i) : back Y G i ∈ p := by
    apply (ker 3 ⟨_,back_degree Y hy G hg i⟩).mp
    change φ (back Y G i) = 0
    have a := congrFun (back_map φ Y G) i
    rw [Yeq,geq,back_front,hz,zero_smul] at a
    exact a
  obtain ⟨L,hL⟩ := lift_row Y hy nq p ((ker 2 Q).mp q0) ht low
    (fun a ha d => linear a ha d.totalDegree_le) G hg mem
  let l (i) := f.symm (L i)
  have leq : φ ∘ (fun i => (L i).val) = eval ∘ l := by
    funext i
    simp [ev,l]
  have fl := front_map φ Y (fun i => (L i).val)
  rw [Yeq,leq,hL] at fl
  have key : front (eval ∘ y) t = front (eval ∘ y) (eval ∘ l) := geq.symm.trans fl
  refine ⟨l,?_⟩
  have lin := front_linear (eval ∘ y) t (eval ∘ l) 1 (-1)
  simpa only [one_smul,neg_one_smul,← sub_eq_add_neg,key,sub_self] using lin

end FanoThreefolds.PanelE.GenusEightRecognition.Pfaffian
