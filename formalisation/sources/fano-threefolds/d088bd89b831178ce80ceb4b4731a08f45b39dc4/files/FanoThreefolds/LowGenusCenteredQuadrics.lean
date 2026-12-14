import FanoThreefolds.LowGenusQuadraticCone
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.MvPolynomial.Basic

open MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)

universe u
namespace FanoThreefolds.PanelE.QuadricNet

private theorem homogeneous_two_of_centered_jets {k ι : Type*} [Field k]
    (a : MvPolynomial ι k) (deg : a.totalDegree ≤ 2) (zero : a.coeff 0 = 0)
    (one : homogeneousComponent 1 a = 0) : a.IsHomogeneous 2 := by
  intro d hd
  change Finsupp.weight (fun _ : ι => (1 : ℕ)) d = 2
  rw [← Finsupp.degree_eq_weight_one]
  have le : d.degree ≤ 2 := (le_totalDegree (mem_support_iff.mpr hd)).trans deg
  have n0 : d.degree ≠ 0 := by
    intro e
    have hd0 := (Finsupp.degree_eq_zero_iff d).mp e
    rw [hd0] at hd
    exact hd zero
  have n1 : d.degree ≠ 1 := by
    intro e
    have z := congrArg (fun f : MvPolynomial ι k => f.coeff d) one
    exact hd (by simpa only [coeff_homogeneousComponent, if_pos e,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] using z)
  omega

private theorem three_independent_in_kernel {k E : Type*} [Field k] [AddCommGroup E] [Module k E]
    (B W : Submodule k E) (L : E →ₗ[k] E) (maps : ∀ b ∈ B, L b ∈ W)
    (dimB : Module.finrank k B = 6) (dimW : Module.finrank k W = 3) :
    ∃ g : Fin 3 → E, LinearIndependent k g ∧ ∀ i, g i ∈ B ∧ L (g i) = 0 := by
  classical
  letI : Module.Finite k B := Module.finite_of_finrank_pos (show 0 < Module.finrank k B by omega)
  letI : Module.Finite k W := Module.finite_of_finrank_pos (show 0 < Module.finrank k W by omega)
  let D : B →ₗ[k] W := (L.comp B.subtype).codRestrict W (fun b => maps b.val b.property)
  have bound : Module.finrank k (LinearMap.range D) ≤ Module.finrank k W :=
    Submodule.finrank_le (LinearMap.range D)
  have rank := D.finrank_range_add_finrank_ker
  have enough : 3 ≤ Module.finrank k (LinearMap.ker D) := by omega
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank enough
  let inc : (LinearMap.ker D) →ₗ[k] E := B.subtype.comp (LinearMap.ker D).subtype
  have inj : Function.Injective inc := Subtype.val_injective.comp Subtype.val_injective
  refine ⟨inc ∘ v, hv.map' inc (LinearMap.ker_eq_bot.mpr inj), ?_⟩
  intro i
  have vanish : D (v i).val = 0 := (v i).property
  exact ⟨(v i).val.property, congrArg (fun w : W => w.val) vanish⟩

set_option maxHeartbeats 500000 in
/-- Six independent affine quadrics through the origin with a three-dimensional
space of possible first jets contain three independent homogeneous quadrics.
The ambient prime ideal need not be homogeneous. -/
theorem exists_three_homogeneous_centered {k ι : Type*} [Field k]
    (p : Ideal (MvPolynomial ι k)) (atZero : ∀ a ∈ p, a.coeff 0 = 0)
    (jetRank : Module.finrank k ((p.restrictScalars k).map (homogeneousComponent 1)) = 3)
    (f : Fin 6 → MvPolynomial ι k) (ind : LinearIndependent k f)
    (mem : ∀ i, f i ∈ p) (degree : ∀ i, (f i).totalDegree ≤ 2) :
    ∃ v : Fin 3 → homogeneousSubmodule ι k 2, LinearIndependent k v ∧ ∀ i, (v i).val ∈ p := by
  classical
  let B := Submodule.span k (Set.range f)
  let W := (p.restrictScalars k).map (homogeneousComponent 1)
  have dimB : Module.finrank k B = 6 := by simpa only [B, Fintype.card_fin] using finrank_span_eq_card ind
  have incl : B ≤ p.restrictScalars k :=
    Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact mem i)
  have bound : B ≤ restrictTotalDegree ι k 2 :=
    Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact (mem_restrictTotalDegree _ _ _).mpr (degree i))
  have maps (b : MvPolynomial ι k) (hb : b ∈ B) : homogeneousComponent 1 b ∈ W := ⟨b,incl hb,rfl⟩
  obtain ⟨g,indg,conditions⟩ := three_independent_in_kernel B W (homogeneousComponent 1) maps dimB jetRank
  let v (i : Fin 3) : homogeneousSubmodule ι k 2 :=
    ⟨g i,homogeneous_two_of_centered_jets (g i)
      ((mem_restrictTotalDegree ι 2 (g i)).mp (bound (conditions i).1))
      (atZero _ (incl (conditions i).1)) (conditions i).2⟩
  have val : (homogeneousSubmodule ι k 2).subtype ∘ v = g := rfl
  refine ⟨v, LinearIndependent.of_comp (homogeneousSubmodule ι k 2).subtype ?_, ?_⟩
  · rw [val]
    exact indg
  · exact fun i => incl (conditions i).1

/-- A nondegenerate height-three prime in six variables, at a point where
its equations have first-jet rank three, cannot have six independent equations
of degree at most two unless a nonzero homogeneous relation is a sum of two
products of linear forms. -/
theorem exists_lowRank_relation_of_six_affine_quadrics {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] (p : Ideal (MvPolynomial (Fin 6) k)) [p.IsPrime]
    (cap : p.height ≤ 3) (low : ∀ a ∈ p, a.totalDegree ≤ 1 → a = 0)
    (atZero : ∀ a ∈ p, a.coeff 0 = 0)
    (jetRank : Module.finrank k ((p.restrictScalars k).map (homogeneousComponent 1)) = 3)
    (f : Fin 6 → MvPolynomial (Fin 6) k) (ind : LinearIndependent k f)
    (mem : ∀ i, f i ∈ p) (degree : ∀ i, (f i).totalDegree ≤ 2) :
    ∃ Q : polyGrading k 5 2, Q ≠ 0 ∧ Q.val ∈ p ∧ ∃ l : Fin 4 → polyGrading k 5 1,
      Q.val = (l 0).val * (l 1).val + (l 2).val * (l 3).val := by
  classical
  obtain ⟨v,indv,each⟩ := exists_three_homogeneous_centered p atZero jetRank f ind mem degree
  refine ⟨v 0,indv.ne_zero 0,each 0,?_⟩
  by_contra high
  have zero := linearComponent_zero_of_three_quadrics v indv p each cap low high
  have bot : (p.restrictScalars k).map (homogeneousComponent 1) = ⊥ := by
    apply le_antisymm _ bot_le
    rintro _ ⟨a,ha,rfl⟩
    exact zero a ha
  rw [bot] at jetRank
  simpa using jetRank

end FanoThreefolds.PanelE.QuadricNet
