import FanoThreefolds.NativeGenusBoundProductRank
import FanoThreefolds.LowGenusQuadricFactorial

open MvPolynomial Module
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)

universe u v w z
namespace FanoThreefolds.PanelE.GenusEightRecognition.Pfaffian

open GenusBound.Products

attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type u} [Field k] {R : Type v} [CommRing R] [Algebra k R]
    {V : Type w} [AddCommGroup V] [Module k V]
    {W : Type z} [AddCommGroup W] [Module k W]

/-- On the affine frame the products supply a twenty dimensional subspace
of the ring of values. Every product combination lifts to a quadric. -/
theorem quadratic_range (φ : MvPolynomial (Fin 6) k →ₐ[k] R)
    (μ : V →ₗ[k] V →ₗ[k] W) (f : V ≃ₗ[k] polyGrading k 5 1)
    (T : W →ₗ[k] R) (inj : Function.Injective T)
    (prod : ∀ x y, T (μ x y) = φ (f x).val * φ (f y).val)
    (dim : finrank k W = 20)
    (span : ∀ P : Submodule k W, (∀ x y, μ x y ∈ P) → P = ⊤) :
    (∀ w, ∃ Q : polyGrading k 5 2, φ Q.val = T w) ∧
    20 ≤ finrank k (LinearMap.range (φ.toLinearMap.comp (polyGrading k 5 2).subtype)) := by
  let D := φ.toLinearMap.comp (polyGrading k 5 2).subtype
  have onto : ∀ w, T w ∈ LinearMap.range D := by
    have top : Submodule.comap T (LinearMap.range D) = ⊤ := by
      apply span
      intro x y
      change T (μ x y) ∈ LinearMap.range D
      exact ⟨⟨(f x).val * (f y).val, SetLike.mul_mem_graded (f x).property (f y).property⟩,
        (map_mul φ (f x).val (f y).val).trans (prod x y).symm⟩
    intro w
    exact (show w ∈ Submodule.comap T (LinearMap.range D) by rw [top]; trivial)
  have inc : LinearMap.range T ≤ LinearMap.range D := by
    rintro _ ⟨w,rfl⟩
    exact onto w
  letI : Module.Finite k (polyGrading k 5 2) :=
    Module.Finite.of_fg (homogeneousSubmodule_fg (Fin 6) k 2)
  exact ⟨onto,dim.ge.trans ((LinearMap.finrank_range_of_inj inj).ge.trans
    (Submodule.finrank_mono inc))⟩

/-- There are no relations of degree at most two other than the
chosen quadric and its scalar multiples. -/
theorem only_quadric (φ : MvPolynomial (Fin 6) k →ₐ[k] R)
    (rank : 20 ≤ finrank k (LinearMap.range (φ.toLinearMap.comp (polyGrading k 5 2).subtype)))
    (p : Ideal (MvPolynomial (Fin 6) k)) (grade : p.IsHomogeneous (polyGrading k 5))
    (linear : ∀ a ∈ p, a.totalDegree ≤ 1 → a = 0)
    (ker : ∀ Q : polyGrading k 5 2, φ Q.val = 0 ↔ Q.val ∈ p)
    (Q : polyGrading k 5 2) (nz : Q.val ≠ 0) (zero : φ Q.val = 0)
    (a : MvPolynomial (Fin 6) k) (mem : a ∈ p) (deg : a.totalDegree ≤ 2) :
    a ∈ Ideal.span {Q.val} := by
  letI : Module.Finite k (polyGrading k 5 2) :=
    Module.Finite.of_fg (homogeneousSubmodule_fg (Fin 6) k 2)
  let D := φ.toLinearMap.comp (polyGrading k 5 2).subtype
  have dim : finrank k (polyGrading k 5 2) = 21 := by
    rw [polyGrading,finrank_homogeneousSubmodule,Fintype.card_fin]
    decide
  have qn : Q ≠ 0 := fun h => nz (congrArg Subtype.val h)
  have bound : finrank k (LinearMap.ker D) ≤ 1 := by
    have r := D.finrank_range_add_finrank_ker
    change 20 ≤ finrank k (LinearMap.range D) at rank
    omega
  have key : Submodule.span k {Q} = LinearMap.ker D :=
    Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr
      (LinearMap.mem_ker.mpr zero)) (by rw [finrank_span_singleton qn]; exact bound)
  rw [← MvPolynomial.sum_homogeneousComponent a]
  apply Ideal.sum_mem
  intro d hd
  have dc : d ≤ a.totalDegree := by simpa using Finset.mem_range.mp hd
  let b := MvPolynomial.homogeneousComponent d a
  have h : b.IsHomogeneous d := homogeneousComponent_mem d a
  have hb : b ∈ p := homogeneousComponent_mem_of_mem grade mem d
  change b ∈ Ideal.span {Q.val}
  by_cases t : d = 2
  · subst d
    let B : polyGrading k 5 2 := ⟨b,h⟩
    have eq : B ∈ LinearMap.ker D := LinearMap.mem_ker.mpr ((ker B).mpr hb)
    rw [← key,Submodule.mem_span_singleton] at eq
    obtain ⟨c,hc⟩ := eq
    exact Ideal.mem_span_singleton.mpr ⟨C c, by
      change B.val = _
      rw [← hc]
      exact (smul_eq_C_mul Q.val c).trans (mul_comm _ _)⟩
  have e : b = 0 := linear _ hb ((h.totalDegree_le).trans (by omega))
  rw [e]
  exact Ideal.zero_mem _

/-- Primitivity of products on the threefold rules out any expression
of the quadric as a sum of two products. -/
theorem high_rank [Infinite k] (φ : MvPolynomial (Fin 6) k →ₐ[k] R)
    (μ : V →ₗ[k] V →ₗ[k] W) (f : V ≃ₗ[k] polyGrading k 5 1)
    (T : W →ₗ[k] R) (inj : Function.Injective T)
    (prod : ∀ x y, T (μ x y) = φ (f x).val * φ (f y).val) (prim : ProductIdentity μ)
    (Q : polyGrading k 5 2) (nz : Q.val ≠ 0) (zero : φ Q.val = 0) :
    ¬ ∃ l : Fin 4 → polyGrading k 5 1,
      Q.val = (l 0).val * (l 1).val + (l 2).val * (l 3).val := by
  rintro ⟨l,eq⟩
  rw [eq,map_add,map_mul,map_mul] at zero
  let g (i) := f.symm (l i)
  have el (i) : f (g i) = l i := f.apply_symm_apply _
  have mul : μ (g 0) (g 1) = μ (-g 2) (g 3) := by
    apply inj
    rw [map_neg,LinearMap.neg_apply,map_neg,prod,prod,el,el,el,el]
    exact eq_neg_of_add_eq_zero_left zero
  apply nz
  apply MvPolynomial.funext
  intro x
  let L := ((aeval x).toLinearMap.comp (polyGrading k 5 1).subtype).comp f.toLinearMap
  have rel := prim _ _ _ _ mul L
  rw [map_neg,neg_mul] at rel
  have val (i) : L (g i) = eval x (l i).val := by
    change aeval x (f (g i)).val = _
    rw [el,aeval_eq_eval]
  rw [eq,map_add,map_mul,map_mul,map_zero,← val,← val,← val,← val,rel,neg_add_cancel]

end FanoThreefolds.PanelE.GenusEightRecognition.Pfaffian
