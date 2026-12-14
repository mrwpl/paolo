import FanoThreefolds.LowGenusThreeQuadricPolar
import FanoThreefolds.PanelBLinearSubstitution
import Mathlib.RingTheory.Nullstellensatz

open AlgebraicGeometry MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open FanoThreefolds.PanelB.LinearSection (variableForm)

universe u
namespace FanoThreefolds.PanelE.LowGenus

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k]

private noncomputable def pulledLinearForm (p : (Fin 5 → k) →ₗ[k] (Fin 4 → k)) :
    ((Fin 4 → k) →ₗ[k] k) →ₗ[k] polyGrading k 4 1 where
  toFun l := ∑ i, l (p (Pi.single i 1)) • variableForm k 4 i
  map_add' l m := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r l := by simp [Finset.smul_sum, smul_smul]

private theorem eval_pulledLinearForm (p : (Fin 5 → k) →ₗ[k] (Fin 4 → k))
    (l : (Fin 4 → k) →ₗ[k] k) (x : Fin 5 → k) :
    eval x (pulledLinearForm p l).val = l (p x) := by
  classical
  let E : polyGrading k 4 1 →ₗ[k] k :=
    (aeval x).toLinearMap.comp (polyGrading k 4 1).subtype
  have Evar (i : Fin 5) : E (variableForm k 4 i) = x i := aeval_X x i
  have decomposed : ∑ i, x i • (Pi.single i 1 : Fin 5 → k) = x := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul, mul_ite]
  change E (∑ i, l (p (Pi.single i 1)) • variableForm k 4 i) = l (p x)
  calc
    _ = ∑ i, l (p (Pi.single i 1)) * x i := by simp [Evar, smul_eq_mul]
    _ = l (p (∑ i, x i • (Pi.single i 1 : Fin 5 → k))) := by
      simp [smul_eq_mul, mul_comm]
    _ = _ := congrArg (fun v => l (p v)) decomposed

private theorem pulledLinearForm_injective (p : (Fin 5 → k) →ₗ[k] (Fin 4 → k))
    (onto : Function.Surjective p) : Function.Injective (pulledLinearForm p) := by
  intro l m h
  apply LinearMap.ext
  intro v
  obtain ⟨x,rfl⟩ := onto v
  exact (eval_pulledLinearForm p l x).symm.trans
    ((congrArg (fun a : polyGrading k 4 1 => eval x a.val) h).trans (eval_pulledLinearForm p m x))

/-- Either the projective Jacobian criterion holds or a genuine hyperplane
section of the quadric is supported on two hyperplanes distinct from the first. -/
theorem quadricJacobian_or_linearSections [IsAlgClosed k] [CharZero k]
    (F : polyGrading k 4 2) (nz : F.val ≠ 0) :
    (∀ j : Fin 5, ∃ n : ℕ, (X j)^n ∈ Ideal.span
      (insert F.val (Set.range fun l => pderiv l F.val))) ∨
    ∃ a c d : polyGrading k 4 1, a ≠ 0 ∧ c ∉ Submodule.span k {a} ∧
      d ∉ Submodule.span k {a} ∧ c.val * d.val ∈ (Ideal.span {F.val, a.val}).radical := by
  classical
  let J : Ideal (MvPolynomial (Fin 5) k) := Ideal.span (insert F.val (Set.range fun i => pderiv i F.val))
  by_cases jac : ∀ j : Fin 5, X j ∈ J.radical
  · exact Or.inl jac
  · push_neg at jac
    obtain ⟨j,hj⟩ := jac
    have witness : ∃ v ∈ zeroLocus k J, v j ≠ 0 := by
      by_contra! h
      apply hj
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := k) J]
      exact mem_vanishingIdeal_iff.mpr fun v hv => (aeval_X v j).trans (h v hv)
    obtain ⟨v,hv,nv⟩ := witness
    have zF : eval v F.val = 0 := hv F.val (Ideal.subset_span (Set.mem_insert _ _))
    have dz (i : Fin 5) : eval v (pderiv i F.val) = 0 :=
      hv _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self i)))
    obtain ⟨p,onto,R,nR,qr⟩ := quadraticFactorsThroughFour F.val F.property nz v j nv zF dz
    obtain ⟨a,c,d,an,cn,dn,escape⟩ := fourVariableQuadric_hyperplane_test R nR
    let T := pulledLinearForm p
    have inj : Function.Injective T := pulledLinearForm_injective p onto
    have distinct (b : (Fin 4 → k) →ₗ[k] k) (out : b ∉ Submodule.span k {a}) :
        T b ∉ Submodule.span k {T a} := by
      intro eq
      obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp eq
      exact out (Submodule.mem_span_singleton.mpr ⟨r,inj ((T.map_smul r a).trans hr)⟩)
    refine Or.inr ⟨T a,T c,T d, fun h => an (inj (h.trans T.map_zero.symm)), distinct c cn,
      distinct d dn, ?_⟩
    let I : Ideal (MvPolynomial (Fin 5) k) := Ideal.span {F.val, (T a).val}
    change (T c).val * (T d).val ∈ I.radical
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := k) I]
    apply mem_vanishingIdeal_iff.mpr
    intro x hx
    have quad := (qr x).symm.trans (show eval x F.val = 0 from
      hx F.val (Ideal.subset_span (by simp)))
    have onA : a (p x) = 0 := (eval_pulledLinearForm p a x).symm.trans
      (show eval x (T a).val = 0 from hx (T a).val (Ideal.subset_span (by simp)))
    change eval x ((T c).val * (T d).val) = 0
    rw [map_mul, eval_pulledLinearForm, eval_pulledLinearForm]
    by_contra nonzero
    exact escape (p x) onA (left_ne_zero_of_mul nonzero) (right_ne_zero_of_mul nonzero) quad

end FanoThreefolds.PanelE.LowGenus
