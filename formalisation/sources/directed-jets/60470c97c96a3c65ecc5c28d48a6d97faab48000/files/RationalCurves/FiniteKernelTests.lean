import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.RingTheory.Artinian.Module
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Detect a vector by finitely many tests and avoid finitely many
proper subspaces over the given infinite field. -/

namespace RationalCurves.Positivity
variable {K E I : Type*} [Field K] [AddCommGroup E] [Module K E]

theorem finitely_detect [FiniteDimensional K E] (p : I → Submodule K E)
    (h : ∀ x : E, (∀ i, x ∈ p i) → x = 0) :
    ∃ s : Finset I, ∀ x : E, (∀ i ∈ s, x ∈ p i) → x = 0 := by
  classical
  let q := fun s : Finset I => ⨅ i ∈ s, p i
  obtain ⟨L,⟨s,rfl⟩,hm⟩ := wellFounded_lt.has_min (Set.range q) ⟨_,⟨∅,rfl⟩⟩
  refine ⟨s,fun x hx => h x fun i => ?_⟩
  have he : q (insert i s) ≤ q s :=
    le_iInf fun j => le_iInf fun hj =>
      iInf₂_le j (Finset.mem_insert_of_mem hj)
  have hq : q s ≤ q (insert i s) :=
    Classical.byContradiction fun hn => hm _ ⟨insert i s,rfl⟩ (lt_of_le_not_ge he hn)
  have hx' : x ∈ q s := by
    simpa only [q,Submodule.mem_iInf] using hx
  exact (hq.trans (iInf₂_le i (Finset.mem_insert_self i s))) hx'

theorem avoid_proper [Infinite K] (p : I → Submodule K E)
    (h : ∀ i, p i ≠ ⊤) (s : Finset I) :
    ∃ v : E, ∀ i ∈ s, v ∉ p i := by
  have hlt := Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt s p h (by simp)
  obtain ⟨v,_,hv⟩ := Set.exists_of_ssubset hlt
  exact ⟨v,fun i hi hx => hv (Set.mem_iUnion₂.mpr ⟨i,hi,hx⟩)⟩

end RationalCurves.Positivity
