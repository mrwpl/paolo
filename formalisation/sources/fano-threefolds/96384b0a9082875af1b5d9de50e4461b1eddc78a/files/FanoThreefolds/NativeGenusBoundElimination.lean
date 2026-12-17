import FanoThreefolds.PanelEPointMarkedCoordinates
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

open MvPolynomial
universe u v
namespace FanoThreefolds.PanelE.GenusBound.GenericLine
noncomputable section

variable {k A B : Type u} [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    [CommRing B] [Algebra k B]

/-- A family of affine equations with no point over an extension of
the generic point is empty after inverting one nonzero base element. -/
theorem eliminate_over_domain (e : A →ₐ[k] B) (I : Ideal B)
    (bad : ∀ (K : Type u) [Field K] [Algebra k K] (φ : B →ₐ[k] K),
      (∀ f ∈ I, φ f = 0) → ¬ Function.Injective (φ.comp e)) :
    ∃ p : A, p ≠ 0 ∧ e p ∈ I := by
  classical
  by_contra! hn
  let S := (nonZeroDivisors A).map e.toMonoidHom
  have dis : Disjoint (I : Set B) S := by
    apply Set.disjoint_left.mpr
    rintro _ hi ⟨p,hp,rfl⟩
    exact hn p (nonZeroDivisors.ne_zero hp) hi
  obtain ⟨q,hq,inc,hd⟩ := Ideal.exists_le_prime_disjoint I S dis
  letI := hq
  let K := q.ResidueField
  let φ := IsScalarTower.toAlgHom k B K
  apply bad K φ (fun _ hf => Ideal.algebraMap_residueField_eq_zero.mpr (inc hf))
  rw [injective_iff_map_eq_zero]
  intro p hp
  by_contra pn
  exact Set.disjoint_left.mp hd (Ideal.algebraMap_residueField_eq_zero.mp hp)
    (show e p ∈ S from ⟨p, mem_nonZeroDivisors_of_ne_zero pn, rfl⟩)

/-- A nonempty principal open in the integral affine parameter space
has a rational point over the original algebraically closed field. -/
theorem rational_away (k : Type u) [Field k] [IsAlgClosed k]
    [Algebra k A] [Algebra.FiniteType k A] (p : A) (hp : p ≠ 0) :
    ∃ ρ : A →ₐ[k] k, ρ p ≠ 0 := by
  letI : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k)
  have jac : (⊥ : Ideal A).jacobson = ⊥ :=
    (inferInstance : IsJacobsonRing A).out (Ideal.isRadical_bot : (⊥ : Ideal A).IsRadical)
  obtain ⟨m,⟨_,hm⟩,hpm⟩ := (Ideal.eq_jacobson_iff_notMem.mp jac) p hp
  letI : m.IsMaximal := hm
  obtain ⟨ρ,hρ⟩ := pointBase_rational_evaluation (k := k) m
  exact ⟨ρ, fun h => hpm (hρ ▸ (RingHom.mem_ker.mpr h : p ∈ RingHom.ker ρ))⟩

variable {σ J : Type} [Fintype σ]

private theorem dual_witness {K : Type*} [Field K] (b : σ → K) (nz : b ≠ 0) :
    ∃ z : σ → K, ∑ i, b i * z i = 1 := by
  classical
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
  change b i ≠ 0 at hi
  refine ⟨fun j => if i = j then (b i)⁻¹ else 0, ?_⟩
  simp [mul_ite, hi]

set_option maxHeartbeats 500000 in
/-- Exclude a nonzero direction satisfying fixed equations and varying
linear conditions. A second vector pairing to one with the direction
tests its nonvanishing without choosing a pivot. -/
theorem avoid_directions (a : σ) (F : J → MvPolynomial σ k) (L : J → σ → A)
    (bad : ∀ (K : Type u) [Field K] [Algebra k K] (ρ : A →ₐ[k] K),
      Function.Injective ρ → ∀ b : σ → K, b a = 0 →
      (∀ j, aeval b (F j) = 0) → (∀ j, ∑ i, b i * ρ (L j i) = 0) → b = 0) :
    ∃ p : A, p ≠ 0 ∧ ∀ (K : Type v) [Field K] [Algebra k K] (ρ : A →ₐ[k] K),
      ρ p ≠ 0 → ∀ b : σ → K, b a = 0 →
      (∀ j, aeval b (F j) = 0) → (∀ j, ∑ i, b i * ρ (L j i) = 0) → b = 0 := by
  classical
  let P := MvPolynomial (σ ⊕ σ) A
  let e := IsScalarTower.toAlgHom k A P
  let y : σ → P := fun i => X (Sum.inl i)
  let w : σ → P := fun i => X (Sum.inr i)
  let d := (∑ i, y i * w i) - 1
  let forms (j : J) := aeval y (F j)
  let rows (j : J) := ∑ i, y i * e (L j i)
  let I : Ideal P := Ideal.span (({y a,d} : Set P) ∪ (Set.range forms ∪ Set.range rows))
  obtain ⟨p,hp,hI⟩ := eliminate_over_domain e I fun K _ _ φ zero inj => by
    have pivot : φ (y a) = 0 := zero _ (Ideal.subset_span (Or.inl (by simp)))
    have eqs (j : J) : aeval (fun i => φ (y i)) (F j) = 0 :=
      (comp_aeval_apply y φ (F j)).symm.trans
        (zero _ (Ideal.subset_span (Or.inr (Or.inl ⟨j,rfl⟩))))
    have linear (j : J) : ∑ i, φ (y i) * φ (e (L j i)) = 0 := by
      have h : φ (rows j) = 0 := zero _ (Ideal.subset_span (Or.inr (Or.inr ⟨j,rfl⟩)))
      simpa only [rows,map_sum,map_mul] using h
    have cancel := bad K (φ.comp e) inj (fun i => φ (y i)) pivot eqs linear
    have vanish (i : σ) : φ (y i) = 0 := congrFun cancel i
    have hd : φ d = 0 := zero _ (Ideal.subset_span (Or.inl (by simp)))
    simp [d,map_sum,vanish] at hd
  refine ⟨p,hp,?_⟩
  intro K _ _ ρ hρ b pivot eqs linear
  by_contra nz
  obtain ⟨z,hz⟩ := dual_witness b nz
  letI : Algebra A K := ρ.toAlgebra
  letI : IsScalarTower k A K := IsScalarTower.of_algebraMap_eq fun r => (ρ.commutes r).symm
  let φ := (aeval (Sum.elim b z) : P →ₐ[A] K).restrictScalars k
  have left : (fun i => φ (y i)) = b :=
    funext fun i => MvPolynomial.aeval_X (R := A) (Sum.elim b z) (Sum.inl i)
  have right : (fun i => φ (w i)) = z :=
    funext fun i => MvPolynomial.aeval_X (R := A) (Sum.elim b z) (Sum.inr i)
  have scalar (r : A) : φ (e r) = ρ r := MvPolynomial.aeval_C (Sum.elim b z) r
  have sub : I ≤ RingHom.ker φ := by
    apply Ideal.span_le.mpr
    rintro f (h | ⟨j,rfl⟩ | ⟨j,rfl⟩)
    · rcases Set.mem_insert_iff.mp h with h | h
      · rw [h]
        exact RingHom.mem_ker.mpr ((congrFun left a).trans pivot)
      · rw [Set.mem_singleton_iff.mp h]
        apply RingHom.mem_ker.mpr
        change φ ((∑ i, y i * w i) - 1) = 0
        rw [map_sub,map_sum,map_one]
        exact sub_eq_zero.mpr ((Finset.sum_congr rfl (fun i _ =>
          (map_mul φ (y i) (w i)).trans (congrArg₂ (· * ·) (congrFun left i)
            (congrFun right i)))).trans hz)
    · change φ (aeval y (F j)) = 0
      rw [comp_aeval_apply,left]
      exact eqs j
    · change φ (∑ i, y i * e (L j i)) = 0
      rw [map_sum]
      exact (Finset.sum_congr rfl fun i _ => (map_mul φ _ _).trans
        (congrArg₂ (· * ·) (congrFun left i) (scalar (L j i)))).trans (linear j)
  exact hρ ((scalar p).symm.trans (RingHom.mem_ker.mp (sub hI)))

end
end FanoThreefolds.PanelE.GenusBound.GenericLine
