import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.Module.Submodule.Union

universe u v w i j

namespace FanoThreefolds.PanelG

/-- Rank-nullity and its lower bound for the kernel of a supplied map over any field. -/
def LinearKernelBounds : Prop :=
  ∀ (k : Type u) [Field k] (V : Type v) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (W : Type w) [AddCommGroup W] [Module k W] [FiniteDimensional k W] (f : V →ₗ[k] W),
    Module.finrank k (LinearMap.range f) + Module.finrank k (LinearMap.ker f) = Module.finrank k V ∧
    Module.finrank k V - Module.finrank k W ≤ Module.finrank k (LinearMap.ker f) ∧
    (Module.finrank k W < Module.finrank k V → ∃ x : V, x ≠ 0 ∧ f x = 0)

/-- Finite avoidance, including the empty family, imposes no dimension bound on the source. -/
def LinearFiniteAvoidance : Prop :=
  ∀ (k : Type u) [Field k] [Infinite k] (V : Type v) [AddCommGroup V] [Module k V]
    (J : Type j) [Finite J] (B : J → Submodule k V),
    (∀ t, B t ≠ ⊤) → ∃ x : V, ∀ t, x ∉ B t

/-- Each forbidden subspace cuts a proper subspace on the supplied positive-dimensional
subspace. A single nonzero vector there avoids them all. -/
def LinearRelativeAvoidance : Prop :=
  ∀ (k : Type u) [Field k] [Infinite k] (V : Type v) [AddCommGroup V] [Module k V]
    (P : Submodule k V) (J : Type j) [Finite J] (B : J → Submodule k V),
    0 < Module.finrank k P → (∀ t, ¬ P ≤ B t) →
    (∀ t, (B t).comap P.subtype ≠ ⊤) ∧
    ∃ x : V, x ∈ P ∧ x ≠ 0 ∧ ∀ t, x ∉ B t

/-- A finite list of linear restrictions with possibly different targets gives a bound on
the dimension of the common kernel. An infinite ground field is needed only in the last clause. -/
def LinearSimultaneousKernels : Prop :=
  ∀ (k : Type u) [Field k] (V : Type v) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (I : Type i) [Fintype I] (W : I → Type w) [∀ a, AddCommGroup (W a)]
    [∀ a, Module k (W a)] [∀ a, FiniteDimensional k (W a)] (f : ∀ a, V →ₗ[k] W a),
    let P := ⨅ a, LinearMap.ker (f a)
    Module.finrank k V - (∑ a, Module.finrank k (W a)) ≤ Module.finrank k P ∧
    ((∑ a, Module.finrank k (W a)) < Module.finrank k V →
      ∃ x : V, x ≠ 0 ∧ ∀ a, f a x = 0) ∧
    (∀ [Infinite k] (J : Type j) [Finite J] (B : J → Submodule k V),
      (∑ a, Module.finrank k (W a)) < Module.finrank k V → (∀ t, ¬ P ≤ B t) →
      ∃ x : V, x ≠ 0 ∧ (∀ a, f a x = 0) ∧ ∀ t, x ∉ B t)

def LinearAvoidanceStatement : Prop :=
  LinearKernelBounds.{u,v,w} ∧ LinearFiniteAvoidance.{u,v,j} ∧
  LinearRelativeAvoidance.{u,v,j} ∧ LinearSimultaneousKernels.{u,v,w,i,j}

/-- Independent expansion in terms of ordinary linear maps, their actual kernels, and
membership in the forbidden spaces, using separate universes for the two finite families. -/
def ExpandedLinearAvoidance : Prop :=
  (∀ (K : Type u) [Field K] (A : Type v) [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    (C : Type w) [AddCommGroup C] [Module K C] [FiniteDimensional K C] (l : A →ₗ[K] C),
    Module.finrank K ↥(LinearMap.range l) + Module.finrank K ↥(LinearMap.ker l) = Module.finrank K A ∧
    Module.finrank K A - Module.finrank K C ≤ Module.finrank K ↥(LinearMap.ker l) ∧
    (Module.finrank K C < Module.finrank K A → ∃ a : A, a ≠ 0 ∧ l a = 0)) ∧
  (∀ (K : Type u) [Field K] [Infinite K] (A : Type v) [AddCommGroup A] [Module K A]
    (T : Type j) [Finite T] (S : T → Submodule K A),
    (∀ t : T, S t ≠ ⊤) → ∃ a : A, ∀ t : T, a ∉ S t) ∧
  (∀ (K : Type u) [Field K] [Infinite K] (A : Type v) [AddCommGroup A] [Module K A]
    (D : Submodule K A) (T : Type j) [Finite T] (S : T → Submodule K A),
    0 < Module.finrank K ↥D → (∀ t : T, ¬ D ≤ S t) →
    (∀ t : T, Submodule.comap D.subtype (S t) ≠ ⊤) ∧
    ∃ a : A, a ∈ D ∧ a ≠ 0 ∧ ∀ t : T, a ∉ S t) ∧
  (∀ (K : Type u) [Field K] (A : Type v) [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    (T : Type i) [Fintype T] (C : T → Type w) [∀ t, AddCommGroup (C t)]
    [∀ t, Module K (C t)] [∀ t, FiniteDimensional K (C t)] (l : (t : T) → A →ₗ[K] C t),
    Module.finrank K A - (∑ t : T, Module.finrank K (C t)) ≤
      Module.finrank K ↥(⨅ t : T, LinearMap.ker (l t)) ∧
    ((∑ t : T, Module.finrank K (C t)) < Module.finrank K A →
      ∃ a : A, a ≠ 0 ∧ ∀ t : T, l t a = 0) ∧
    (∀ [Infinite K] (J : Type j) [Finite J] (S : J → Submodule K A),
      (∑ t : T, Module.finrank K (C t)) < Module.finrank K A →
      (∀ b : J, ¬ (⨅ t : T, LinearMap.ker (l t)) ≤ S b) →
      ∃ a : A, a ≠ 0 ∧ (∀ t : T, l t a = 0) ∧ ∀ b : J, a ∉ S b))

example : LinearAvoidanceStatement.{u,v,w,i,j} = ExpandedLinearAvoidance.{u,v,w,i,j} := rfl

end FanoThreefolds.PanelG
