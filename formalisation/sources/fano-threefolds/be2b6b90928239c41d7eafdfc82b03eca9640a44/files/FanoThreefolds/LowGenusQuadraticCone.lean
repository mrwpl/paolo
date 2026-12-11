import FanoThreefolds.LowGenusQuadricNet
import StacksFrontier.RingTheory.GradedAlgebra.Proj.HomogeneousPrimes
import Mathlib.RingTheory.Ideal.Height

open MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)

universe u
namespace FanoThreefolds.PanelE.QuadricNet

private theorem minimalPrime_of_three_steps {R : Type*} [CommRing R] [IsDomain R]
    (p q₁ q₂ J : Ideal R) [p.IsPrime] [q₁.IsPrime] [q₂.IsPrime]
    (one : ⊥ < q₁) (two : q₁ < q₂) (three : q₂ < J) (inc : J ≤ p)
    (cap : p.height ≤ 3) : p ∈ J.minimalPrimes := by
  refine ⟨⟨inferInstance,inc⟩, ?_⟩
  intro r hr rp
  by_contra nle
  letI : r.IsPrime := hr.1
  have step₁ := Ideal.height_add_one_le_of_lt_of_isPrime one
  have oneLe : (1 : ℕ∞) ≤ q₁.height :=
    (by simpa using add_le_add_right (zero_le (⊥ : Ideal R).height) 1 :
      (1 : ℕ∞) ≤ (⊥ : Ideal R).height + 1).trans step₁
  have twoLe : (2 : ℕ∞) ≤ q₂.height :=
    (show (1 : ℕ∞) + 1 ≤ q₁.height + 1 from add_le_add oneLe le_rfl).trans
      (Ideal.height_add_one_le_of_lt_of_isPrime two)
  have threeLe : (3 : ℕ∞) ≤ r.height :=
    (show (2 : ℕ∞) + 1 ≤ q₂.height + 1 from add_le_add twoLe le_rfl).trans
      (Ideal.height_add_one_le_of_lt_of_isPrime (three.trans_le hr.2))
  have fourLe : (4 : ℕ∞) ≤ p.height :=
    (show (3 : ℕ∞) + 1 ≤ r.height + 1 from add_le_add threeLe le_rfl).trans
      (Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_not_ge rp nle))
  exact (by decide : ¬ (4 : ℕ∞) ≤ 3) (fourLe.trans cap)

attribute [local instance] MvPolynomial.gradedAlgebra

/-- A height-three prime containing three independent quadrics is an actual homogeneous
component of their cone when the two prefix ideals are prime. The prime itself need
not be homogeneous in the hypotheses. -/
theorem homogeneous_of_three_quadrics {k : Type u} [Field k] {n : ℕ}
    (v : Fin 3 → polyGrading k n 2) (ind : LinearIndependent k v)
    (p : Ideal (MvPolynomial (Fin (n+1)) k)) [p.IsPrime]
    (mem : ∀ i, (v i).val ∈ p) (cap : p.height ≤ 3)
    (first : (Ideal.span {(v 0).val}).IsPrime)
    (pair : (Ideal.span {(v 0).val,(v 1).val}).IsPrime) :
    p.IsHomogeneous (homogeneousSubmodule (Fin (n+1)) k) := by
  classical
  let q₁ := Ideal.span {(v 0).val}
  let q₂ := Ideal.span {(v 0).val,(v 1).val}
  let J := Ideal.span (Set.range (fun i : Fin 3 => (v i).val))
  letI : q₁.IsPrime := first
  letI : q₂.IsPrime := pair
  have jmem (i : Fin 3) : (v i).val ∈ J := Ideal.subset_span ⟨i,rfl⟩
  have one : ⊥ < q₁ := by
    apply lt_of_le_not_ge bot_le
    intro le
    exact ind.ne_zero 0 (Subtype.ext (le (Ideal.mem_span_singleton_self (v 0).val)))
  have two : q₁ < q₂ := by
    apply lt_of_le_not_ge (Ideal.span_le.mpr
      (Set.singleton_subset_iff.mpr (Ideal.subset_span (Set.mem_insert _ _))))
    intro le
    exact second_notMem_singleton v ind
      (le (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  have three : q₂ < J := by
    apply lt_of_le_not_ge
    · apply Ideal.span_le.mpr
      intro a ha
      rcases Set.mem_insert_iff.mp ha with rfl | ha
      · exact jmem 0
      · exact Set.mem_singleton_iff.mp ha ▸ jmem 1
    · intro le
      exact third_notMem_pair v ind (le (jmem 2))
  have inc : J ≤ p := Ideal.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact mem i)
  have hom : J.IsHomogeneous (homogeneousSubmodule (Fin (n+1)) k) := by
    apply Ideal.homogeneous_span
    rintro _ ⟨i,rfl⟩
    exact ⟨2,(v i).property⟩
  exact Ideal.IsHomogeneous.isHomogeneous_of_mem_minimalPrimes _ hom
    (minimalPrime_of_three_steps p q₁ q₂ J one two three inc cap)

/-- At the vertex of one of these cones every equation has zero first jet if
the component spans its affine ambient space. -/
theorem linearComponent_zero_of_three_quadrics {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {n : ℕ} (v : Fin 3 → polyGrading k n 2) (ind : LinearIndependent k v)
    (p : Ideal (MvPolynomial (Fin (n+1)) k)) [p.IsPrime] (mem : ∀ i, (v i).val ∈ p)
    (cap : p.height ≤ 3) (low : ∀ a ∈ p, a.totalDegree ≤ 1 → a = 0)
    (high : ¬ ∃ l : Fin 4 → polyGrading k n 1,
      (v 0).val = (l 0).val * (l 1).val + (l 2).val * (l 3).val) :
    ∀ a ∈ p, homogeneousComponent 1 a = 0 := by
  obtain ⟨first,pair⟩ := first_two_prime v ind p mem low high
  have hom := homogeneous_of_three_quadrics v ind p mem cap first pair
  intro a ha
  exact low _ (homogeneousComponent_mem_of_mem hom ha 1)
    (homogeneousComponent_isHomogeneous 1 a).totalDegree_le

end FanoThreefolds.PanelE.QuadricNet
