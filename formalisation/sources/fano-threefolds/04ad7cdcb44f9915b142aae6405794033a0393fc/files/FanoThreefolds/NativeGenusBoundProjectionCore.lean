import FanoThreefolds.LowGenusCenteredQuadrics
import Mathlib.Data.Nat.Choose.Basic

open MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Projection
open FanoThreefolds.PanelE.QuadricNet

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The expected count of independent quadrics of a threefold of
minimal degree in projective space of dimension n + 5. -/
def count (n : ℕ) : ℕ := (n + 3).choose 2

theorem count_succ (n : ℕ) : count (n + 1) = n + 3 + count n := by
  change (n + 3 + 1).choose (1 + 1) = n + 3 + (n + 3).choose 2
  rw [Nat.choose_succ_succ',Nat.choose_one_right]

theorem count_pos (n : ℕ) : 0 < count n :=
  Nat.choose_pos (by omega : 2 ≤ n + 3)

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

private theorem independent_in_kernel {n : ℕ} {k E : Type*} [Field k] [AddCommGroup E] [Module k E]
    (B W : Submodule k E) (L : E →ₗ[k] E) (maps : ∀ b ∈ B, L b ∈ W)
    (dimB : Module.finrank k B = count (n+1)) (pos : 0 < Module.finrank k W)
    (dimW : Module.finrank k W ≤ n + 3) :
    ∃ g : Fin (count n) → E, LinearIndependent k g ∧ ∀ i, g i ∈ B ∧ L (g i) = 0 := by
  classical
  have diff := count_succ n
  letI : Module.Finite k B := Module.finite_of_finrank_pos (show 0 < Module.finrank k B by omega)
  letI : Module.Finite k W := Module.finite_of_finrank_pos (show 0 < Module.finrank k W by omega)
  let D : B →ₗ[k] W := (L.comp B.subtype).codRestrict W (fun b => maps b.val b.property)
  have bound : Module.finrank k (LinearMap.range D) ≤ Module.finrank k W :=
    Submodule.finrank_le (LinearMap.range D)
  have rank := D.finrank_range_add_finrank_ker
  have enough : count n ≤ Module.finrank k (LinearMap.ker D) := by omega
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank enough
  let inc : (LinearMap.ker D) →ₗ[k] E := B.subtype.comp (LinearMap.ker D).subtype
  have inj : Function.Injective inc := Subtype.val_injective.comp Subtype.val_injective
  refine ⟨inc ∘ v, hv.map' inc (LinearMap.ker_eq_bot.mpr inj), ?_⟩
  intro i
  have vanish : D (v i).val = 0 := (v i).property
  exact ⟨(v i).val.property, congrArg (fun w : W => w.val) vanish⟩

set_option maxHeartbeats 500000 in
/-- Centred quadrics with zero first jet are homogeneous. The projection loses
only the dimension of the space of linear terms. -/
theorem homogeneous_centered {n : ℕ} {k ι : Type*} [Field k]
    (p : Ideal (MvPolynomial ι k)) (atZero : ∀ a ∈ p, a.coeff 0 = 0)
    (pos : 0 < Module.finrank k ((p.restrictScalars k).map (homogeneousComponent 1)))
    (jetRank : Module.finrank k ((p.restrictScalars k).map (homogeneousComponent 1)) ≤ n + 3)
    (f : Fin (count (n+1)) → MvPolynomial ι k) (ind : LinearIndependent k f)
    (mem : ∀ i, f i ∈ p) (degree : ∀ i, (f i).totalDegree ≤ 2) :
    ∃ v : Fin (count n) → homogeneousSubmodule ι k 2, LinearIndependent k v ∧ ∀ i, (v i).val ∈ p := by
  classical
  let B := Submodule.span k (Set.range f)
  let W := (p.restrictScalars k).map (homogeneousComponent 1)
  have dimB : Module.finrank k B = count (n+1) := by simpa only [B, Fintype.card_fin] using finrank_span_eq_card ind
  have incl : B ≤ p.restrictScalars k :=
    Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact mem i)
  have bound : B ≤ restrictTotalDegree ι k 2 :=
    Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact (mem_restrictTotalDegree _ _ _).mpr (degree i))
  have maps (b : MvPolynomial ι k) (hb : b ∈ B) : homogeneousComponent 1 b ∈ W := ⟨b,incl hb,rfl⟩
  obtain ⟨g,indg,conditions⟩ := independent_in_kernel (n := n) B W (homogeneousComponent 1) maps dimB pos jetRank
  let v (i : Fin (count n)) : homogeneousSubmodule ι k 2 :=
    ⟨g i,homogeneous_two_of_centered_jets (g i)
      ((mem_restrictTotalDegree ι 2 (g i)).mp (bound (conditions i).1))
      (atZero _ (incl (conditions i).1)) (conditions i).2⟩
  have val : (homogeneousSubmodule ι k 2).subtype ∘ v = g := rfl
  refine ⟨v, LinearIndependent.of_comp (homogeneousSubmodule ι k 2).subtype ?_, ?_⟩
  · rw [val]
    exact indg
  · exact fun i => incl (conditions i).1

def LowRank {k : Type u} [Field k] (m : ℕ) (p : Ideal (MvPolynomial (Fin (m+1)) k)) : Prop :=
  ∃ Q : polyGrading k m 2, Q ≠ 0 ∧ Q.val ∈ p ∧ ∃ l : Fin 4 → polyGrading k m 1,
    Q.val = (l 0).val * (l 1).val + (l 2).val * (l 3).val

/-- A homogeneous nondegenerate prime of height at most n + 2 in
m + 6 variables has a low rank relation once it contains count n
independent quadrics. The indices need not coincide. -/
def ConeEstimate (k : Type u) [Field k] (m n : ℕ) : Prop :=
  ∀ (p : Ideal (MvPolynomial (Fin (m+6)) k)) [p.IsPrime],
    p.IsHomogeneous (polyGrading k (m+5)) → p.height ≤ ((n+2 : ℕ) : ℕ∞) →
    (∀ a ∈ p, a.totalDegree ≤ 1 → a = 0) →
    ∀ v : Fin (count n) → polyGrading k (m+5) 2, LinearIndependent k v →
      (∀ i, (v i).val ∈ p) → LowRank (m+5) p

/-- The threefold case. -/
abbrev ConeBound (k : Type u) [Field k] (n : ℕ) : Prop := ConeEstimate k n n

theorem cone_base_at (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (m : ℕ) :
    ConeEstimate k m 0 := by
  classical
  refine fun p _ _ cap low v ind mem => ?_
  change p.height ≤ 2 at cap
  letI : NeZero (count 0) := ⟨(count_pos 0).ne'⟩
  change (Fin 3 → polyGrading k (m+5) 2) at v
  refine ⟨v 0,ind.ne_zero 0,mem 0,?_⟩
  by_contra high
  obtain ⟨first,pair⟩ := first_two_prime v ind p mem low high
  let q₁ := Ideal.span {(v 0).val}
  let q₂ := Ideal.span {(v 0).val,(v 1).val}
  letI : q₁.IsPrime := first
  letI : q₂.IsPrime := pair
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
  have three : q₂ < p := by
    apply lt_of_le_not_ge
    · apply Ideal.span_le.mpr
      intro a ha
      rcases Set.mem_insert_iff.mp ha with rfl | ha
      · exact mem 0
      · rw [Set.mem_singleton_iff] at ha
        subst a
        exact mem 1
    · intro le
      exact third_notMem_pair v ind (le (mem 2))
  have oneLe : (1 : ℕ∞) ≤ q₁.height :=
    (by simpa using add_le_add_right (zero_le (⊥ : Ideal (MvPolynomial (Fin (m+6)) k)).height) 1 :
      (1 : ℕ∞) ≤ (⊥ : Ideal (MvPolynomial (Fin (m+6)) k)).height + 1).trans
        (Ideal.height_add_one_le_of_lt_of_isPrime one)
  have twoLe : (2 : ℕ∞) ≤ q₂.height :=
    (show (1 : ℕ∞) + 1 ≤ q₁.height + 1 from add_le_add oneLe le_rfl).trans
      (Ideal.height_add_one_le_of_lt_of_isPrime two)
  have threeLe : (3 : ℕ∞) ≤ p.height :=
    (show (2 : ℕ∞) + 1 ≤ q₂.height + 1 from add_le_add twoLe le_rfl).trans
      (Ideal.height_add_one_le_of_lt_of_isPrime three)
  exact (by decide : ¬ (3 : ℕ∞) ≤ 2) (threeLe.trans cap)

theorem cone_base (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] : ConeBound k 0 :=
  cone_base_at k 0

/-- At the centre of projection the kernel cannot be homogeneous, since
it has a nonzero first jet and contains no nonzero linear polynomial.
Its homogeneous core is therefore prime of strictly smaller height. -/
theorem centered_step_at {k : Type u} [Field k] {m n : ℕ} (ih : ConeEstimate k m n)
    (p : Ideal (MvPolynomial (Fin (m+6)) k)) [hp : p.IsPrime]
    (cap : p.height ≤ ((n+3 : ℕ) : ℕ∞))
    (low : ∀ a ∈ p, a.totalDegree ≤ 1 → a = 0)
    (atZero : ∀ a ∈ p, a.coeff 0 = 0)
    (pos : 0 < Module.finrank k ((p.restrictScalars k).map (homogeneousComponent 1)))
    (rank : Module.finrank k ((p.restrictScalars k).map (homogeneousComponent 1)) ≤ n + 3)
    (f : Fin (count (n+1)) → MvPolynomial (Fin (m+6)) k) (ind : LinearIndependent k f)
    (mem : ∀ i, f i ∈ p) (degree : ∀ i, (f i).totalDegree ≤ 2) :
    LowRank (m+5) p := by
  classical
  let P := p.homogeneousCore (polyGrading k (m+5))
  letI : P.toIdeal.IsPrime := hp.homogeneousCore
  have incl : P.toIdeal ≤ p := Ideal.toIdeal_homogeneousCore_le _ _
  have strict : P.toIdeal < p := by
    refine lt_of_le_of_ne incl ?_
    intro eq
    have hom := P.isHomogeneous
    rw [eq] at hom
    have zero : (p.restrictScalars k).map (homogeneousComponent 1) = ⊥ := by
      apply le_antisymm _ bot_le
      rintro _ ⟨a,ha,rfl⟩
      exact low _ (homogeneousComponent_mem_of_mem hom ha 1)
        (homogeneousComponent_isHomogeneous 1 a).totalDegree_le
    rw [zero] at pos
    simpa using pos
  have height : P.toIdeal.height ≤ ((n+2 : ℕ) : ℕ∞) := by
    apply (ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp
    have step := (Ideal.height_add_one_le_of_lt_of_isPrime strict).trans cap
    simpa only [Nat.cast_add,Nat.cast_ofNat,add_assoc,show (2:ℕ∞) + 1 = 3 from rfl] using step
  obtain ⟨v,indv,each⟩ := homogeneous_centered (n := n) p atZero pos rank f ind mem degree
  have inCore (i : Fin (count n)) : (v i).val ∈ P.toIdeal :=
    Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨2,(v i).property⟩ (each i)
  obtain ⟨Q,nz,van,l,pair⟩ := ih P.toIdeal P.isHomogeneous height
    (fun a ha => low a (incl ha)) v indv inCore
  exact ⟨Q,nz,incl van,l,pair⟩

theorem centered_step {k : Type u} [Field k] {n : ℕ} (ih : ConeBound k n)
    (p : Ideal (MvPolynomial (Fin (n+6)) k)) [hp : p.IsPrime]
    (cap : p.height ≤ ((n+3 : ℕ) : ℕ∞))
    (low : ∀ a ∈ p, a.totalDegree ≤ 1 → a = 0)
    (atZero : ∀ a ∈ p, a.coeff 0 = 0)
    (pos : 0 < Module.finrank k ((p.restrictScalars k).map (homogeneousComponent 1)))
    (rank : Module.finrank k ((p.restrictScalars k).map (homogeneousComponent 1)) ≤ n + 3)
    (f : Fin (count (n+1)) → MvPolynomial (Fin (n+6)) k) (ind : LinearIndependent k f)
    (mem : ∀ i, f i ∈ p) (degree : ∀ i, (f i).totalDegree ≤ 2) :
    LowRank (n+5) p := by
  exact centered_step_at ih p cap low atZero pos rank f ind mem degree

end FanoThreefolds.PanelE.GenusBound.Projection
