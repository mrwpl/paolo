import FanoThreefolds.NativeGenusBoundImageQuadrics
import Mathlib.Algebra.MvPolynomial.PDeriv

open AlgebraicGeometry MvPolynomial
open scoped Pointwise
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)

universe u v w
namespace FanoThreefolds.PanelE.GenusBound.Projection

attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

variable {k : Type u} [Field k] {K : Type v} [Field K] [Algebra k K]

section Polar

variable {ι : Type*} [Fintype ι] (a b : ι → K)

/-- The directional derivative of a homogeneous equation in ambient coordinates. -/
def directional (F : MvPolynomial ι k) : K := ∑ i, b i * aeval a (pderiv i F)

private theorem directional_add (F G : MvPolynomial ι k) :
    directional a b (F+G) = directional a b F + directional a b G := by
  simp only [directional,map_add,mul_add,Finset.sum_add_distrib]

private theorem directional_C_mul (r : k) (F : MvPolynomial ι k) :
    directional a b (C r * F) = algebraMap k K r * directional a b F := by
  unfold directional
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [pderiv_C_mul,map_mul,aeval_C,mul_left_comm]

private theorem directional_product (i j : ι) :
    directional a b (X i * X j : MvPolynomial ι k) = b i * a j + b j * a i := by
  classical
  have dx (r s : ι) : aeval a (pderiv r (X s : MvPolynomial ι k)) =
      if s = r then (1 : K) else 0 := by
    by_cases h : s = r
    · subst s
      simp
    · rw [if_neg h,pderiv_X_of_ne h,map_zero]
  simp only [directional,pderiv_mul,map_add,map_mul,dx,aeval_X,mul_add,
    Finset.sum_add_distrib,ite_mul,mul_ite,zero_mul,one_mul,mul_zero,mul_one,
    Finset.sum_ite_eq,Finset.mem_univ,if_true]

variable {A : Type w} [CommRing A] [Algebra k A] [Algebra K A] [IsScalarTower k K A]

/-- The full polar identity is polynomial in both parameters. -/
theorem quadric_on_line (z t : A) (F : MvPolynomial ι k) (hom : F.IsHomogeneous 2) :
    aeval (fun i => z * algebraMap K A (a i) + t * algebraMap K A (b i)) F =
      z^2 * algebraMap K A (aeval a F) + z*t * algebraMap K A (directional a b F) +
        t^2 * algebraMap K A (aeval b F) := by
  classical
  let vars : Set (MvPolynomial ι k) := Set.range X
  have gen : F ∈ Submodule.span k (vars * vars) := by
    have h : F ∈ homogeneousSubmodule ι k 2 := hom
    rw [← homogeneousSubmodule_one_pow,pow_two,homogeneousSubmodule_one_eq_span_X,
      Submodule.span_mul_span] at h
    exact h
  refine Submodule.span_induction (p := fun G _ =>
    aeval (fun i => z * algebraMap K A (a i) + t * algebraMap K A (b i)) G =
      z^2 * algebraMap K A (aeval a G) + z*t * algebraMap K A (directional a b G) +
        t^2 * algebraMap K A (aeval b G)) ?_ ?_ ?_ ?_ gen
  · intro G hG
    obtain ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩ := Set.mem_mul.mp hG
    simp only [directional_product,map_mul,map_add,aeval_X]
    ring
  · simp [directional]
  · intro G H _ _ hg hh
    simp only [map_add,directional_add,hg,hh]
    ring
  · intro r G _ hg
    simp only [MvPolynomial.smul_eq_C_mul,directional_C_mul,map_mul,aeval_C,
      ← IsScalarTower.algebraMap_apply,hg]
    ring

end Polar

section Parameters

variable {N : ℕ} (a b : Fin (N+1) → K)

def lineVariables (i : Fin (N+1)) : MvPolynomial (Fin 2) K :=
  X 0 * C (a i) + X 1 * C (b i)

theorem specialize_line {A : Type w} [CommRing A] [Algebra k A] [Algebra K A]
    [IsScalarTower k K A] (z t : A) (F : MvPolynomial (Fin (N+1)) k)
    (zero : aeval (lineVariables a b) F = 0) :
    aeval (fun i => z * algebraMap K A (a i) + t * algebraMap K A (b i)) F = 0 := by
  let h : MvPolynomial (Fin 2) K →ₐ[K] A := aeval ![z,t]
  have point (i : Fin (N+1)) : h (lineVariables a b i) =
      z * algebraMap K A (a i) + t * algebraMap K A (b i) := by
    simp [h,lineVariables,aeval_X,aeval_C]
  have eq := MvPolynomial.comp_aeval_apply (lineVariables a b) (h.restrictScalars k) F
  rw [zero,map_zero] at eq
  have same : (fun i => (h.restrictScalars k) (lineVariables a b i)) =
      (fun i => z * algebraMap K A (a i) + t * algebraMap K A (b i)) := funext point
  rw [same] at eq
  exact eq.symm

/-- A choice of homogeneous coordinates over a field extension is used
only through evaluation of homogeneous forms. -/
def presents (k : Type u) [Field k] [Algebra k K]
    (x : AlgebraicGeometry.Proj (polyGrading k N)) (v : Fin (N+1) → K) : Prop :=
  ∀ d : ℕ, ∀ F : polyGrading k N d, aeval v F.val = 0 ↔ F.val ∈ x.asHomogeneousIdeal

private theorem line_core_le (x : AlgebraicGeometry.Proj (polyGrading k N))
    (rep : presents k x a) :
    ((RingHom.ker (aeval (lineVariables a b) :
      MvPolynomial (Fin (N+1)) k →ₐ[k] MvPolynomial (Fin 2) K)).homogeneousCore
        (polyGrading k N)).toIdeal ≤ x.asHomogeneousIdeal.toIdeal := by
  let J := RingHom.ker (aeval (lineVariables a b) :
    MvPolynomial (Fin (N+1)) k →ₐ[k] MvPolynomial (Fin 2) K)
  let H := J.homogeneousCore (polyGrading k N)
  intro F hF
  rw [← MvPolynomial.sum_homogeneousComponent F]
  apply Ideal.sum_mem
  intro d _
  let G : polyGrading k N d := ⟨homogeneousComponent d F,homogeneousComponent_mem d F⟩
  have mem : G.val ∈ J := Ideal.toIdeal_homogeneousCore_le _ _
    (homogeneousComponent_mem_of_mem H.isHomogeneous hF d)
  apply (rep d G).mp
  simpa only [Algebra.algebraMap_self_apply,one_mul,zero_mul,add_zero] using
    specialize_line a b (1 : K) 0 G.val (RingHom.mem_ker.mp mem)

set_option maxHeartbeats 480000 in
/-- Let x belong to just the selected component. If a second point
belongs to the quadratic locus and its vector lies in the tangent
space at x, the whole parametrized line satisfies every equation of
the component, over the chosen extension field. -/
theorem line_on_component (P : Ideal (MvPolynomial (Fin (N+1)) k))
    (x : AlgebraicGeometry.Proj (polyGrading k N)) (rep : presents k x a)
    {ι : Type*} (F : ι → polyGrading k N 2)
    (isolated : ∀ q : Ideal (MvPolynomial (Fin (N+1)) k), q.IsPrime →
      (∀ i, (F i).val ∈ q) → q ≤ x.asHomogeneousIdeal.toIdeal → P ≤ q)
    (first : ∀ i, (F i).val ∈ x.asHomogeneousIdeal)
    (second : ∀ i, aeval b (F i).val = 0)
    (tangent : ∀ i, directional a b (F i).val = 0)
    (G : MvPolynomial (Fin (N+1)) k) (mem : G ∈ P) :
    aeval (lineVariables a b) G = 0 := by
  let J := RingHom.ker (aeval (lineVariables a b) :
    MvPolynomial (Fin (N+1)) k →ₐ[k] MvPolynomial (Fin 2) K)
  let H := J.homogeneousCore (polyGrading k N)
  have prime : J.IsPrime := RingHom.ker_isPrime _
  have inside (i : ι) : (F i).val ∈ H.toIdeal := by
    apply Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨2,(F i).property⟩
    apply RingHom.mem_ker.mpr
    have e := quadric_on_line a b (X 0 : MvPolynomial (Fin 2) K) (X 1) (F i).val (F i).property
    rw [(rep 2 (F i)).mpr (first i),second i,tangent i] at e
    simp only [map_zero,mul_zero,add_zero] at e
    exact e
  have le := isolated H.toIdeal prime.homogeneousCore inside (line_core_le a b x rep)
  exact RingHom.mem_ker.mp (show G ∈ J from Ideal.toIdeal_homogeneousCore_le _ _ (le mem))

end Parameters
end
end FanoThreefolds.PanelE.GenusBound.Projection
