import FanoThreefolds.PanelBRecognitionAlgebra
import Mathlib.RingTheory.Regular.RegularSequence

open MvPolynomial

universe u v
namespace FanoThreefolds.PanelE.QuadricNet

/-- In the degree of two homogeneous generators their ideal consists of scalar combinations. -/
theorem scalars_of_mem_homogeneous_pair {k : Type u} [Field k] {ι : Type v}
    {n : ℕ} (F G T : homogeneousSubmodule ι k n)
    (h : T.val ∈ Ideal.span {F.val, G.val}) :
    ∃ a b : k, a • F + b • G = T := by
  obtain ⟨s,t,eq⟩ := Ideal.mem_span_pair.mp h
  refine ⟨constantCoeff s,constantCoeff t,Subtype.ext ?_⟩
  change constantCoeff s • F.val + constantCoeff t • G.val = T.val
  have hh := congrArg (homogeneousComponent n) eq
  rw [map_add, PanelB.projection_of_product_homogeneous n s F.val F.property,
    PanelB.projection_of_product_homogeneous n t G.val G.property,
    homogeneousComponent_eq_self T.property] at hh
  exact hh

theorem third_notMem_pair {k : Type u} [Field k] {ι : Type v} {n : ℕ}
    (v : Fin 3 → homogeneousSubmodule ι k n) (ind : LinearIndependent k v) :
    (v 2).val ∉ Ideal.span {(v 0).val, (v 1).val} := by
  intro mem
  obtain ⟨a,b,eq⟩ := scalars_of_mem_homogeneous_pair (v 0) (v 1) (v 2) mem
  apply ind.notMem_span_image (s := ({0,1} : Set (Fin 3))) (x := 2) (by decide)
  rw [← eq]
  have m (j : Fin 3) (hj : j ∈ ({0,1} : Set (Fin 3))) :
      v j ∈ Submodule.span k (v '' ({0,1} : Set (Fin 3))) :=
    Submodule.subset_span ⟨j,hj,rfl⟩
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (m 0 (by decide)))
    (Submodule.smul_mem _ _ (m 1 (by decide)))

/-- After a prime prefix a new element outside the prefix ideal is regular
on the genuine successive quotient module. -/
private theorem append_after_prime {R : Type*} [CommRing R] (l : List R) (a : R)
    (prime : (Ideal.ofList l).IsPrime) (outside : a ∉ Ideal.ofList l)
    (h : RingTheory.Sequence.IsWeaklyRegular R l) :
    RingTheory.Sequence.IsWeaklyRegular R (l ++ [a]) := by
  refine (RingTheory.Sequence.isWeaklyRegular_append_iff R l [a]).2 ⟨h,?_⟩
  rw [RingTheory.Sequence.isWeaklyRegular_singleton_iff, Ideal.smul_eq_mul, Ideal.mul_top]
  apply (isSMulRegular_quotient_iff_mem_of_smul_mem (Ideal.ofList l) a).2
  intro z hz
  exact (prime.mem_or_mem hz).resolve_left outside

/-- Three independent equations of a single positive degree are a regular sequence
once the first two successive homogeneous ideals are prime. -/
theorem regular_of_prime_pair {k : Type u} [Field k] {ι : Type v} {n : ℕ} (positive : 0 < n)
    (v : Fin 3 → homogeneousSubmodule ι k n) (ind : LinearIndependent k v)
    (first : (Ideal.span {(v 0).val}).IsPrime)
    (pair : (Ideal.span {(v 0).val, (v 1).val}).IsPrime) :
    RingTheory.Sequence.IsRegular (MvPolynomial ι k) [(v 0).val,(v 1).val,(v 2).val] := by
  classical
  let R := MvPolynomial ι k
  have f0 : (v 0).val ≠ 0 := fun h => ind.ne_zero 0 (Subtype.ext h)
  have firstWeak := (RingTheory.Sequence.isWeaklyRegular_singleton_iff R (v 0).val).2
    (fun x y h => mul_left_cancel₀ f0 h)
  have secondOutside : (v 1).val ∉ Ideal.span {(v 0).val} := by
    intro h
    have h' : (v 1).val ∈ Ideal.span {(v 0).val,(v 0).val} := by simpa using h
    obtain ⟨a,b,eq⟩ := scalars_of_mem_homogeneous_pair (v 0) (v 0) (v 1) h'
    apply ind.notMem_span_image (s := ({0} : Set (Fin 3))) (x := 1) (by decide)
    rw [Set.image_singleton, ← eq, ← add_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  have pairWeak := append_after_prime [(v 0).val] (v 1).val
    (by rwa [Ideal.ofList_singleton]) (by rwa [Ideal.ofList_singleton]) firstWeak
  have pairEq : Ideal.ofList [(v 0).val,(v 1).val] = Ideal.span {(v 0).val,(v 1).val} := by
    rw [Ideal.ofList_cons, Ideal.ofList_singleton, Ideal.span_insert]
  refine ⟨append_after_prime [(v 0).val,(v 1).val] (v 2).val (pairEq.symm ▸ pair)
    (fun h => third_notMem_pair v ind (pairEq ▸ h)) pairWeak, ?_⟩
  have mem (i : Fin 3) : (v i).val ∈ RingHom.ker (constantCoeff : R →+* k) := by
    change (v i).val.coeff 0 = 0
    exact (v i).property.coeff_eq_zero (by simpa using positive.ne)
  have le : Ideal.ofList [(v 0).val,(v 1).val,(v 2).val] ≤
      RingHom.ker (constantCoeff : R →+* k) := by
    rw [Ideal.ofList_cons, Ideal.ofList_cons, Ideal.ofList_singleton, sup_le_iff, sup_le_iff]
    exact ⟨Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (mem 0)),
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (mem 1)),
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (mem 2))⟩
  rw [Ideal.smul_eq_mul, Ideal.mul_top]
  exact fun h => (RingHom.ker_ne_top (constantCoeff : R →+* k)) (top_unique (h.le.trans le))

end FanoThreefolds.PanelE.QuadricNet
