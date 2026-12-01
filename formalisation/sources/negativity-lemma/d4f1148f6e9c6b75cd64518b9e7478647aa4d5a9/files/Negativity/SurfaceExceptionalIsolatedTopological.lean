import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Sober

/-! A point of a Noetherian sober space which is both closed and has no
other generalization is an open point. This is the finite-irreducible-
component step needed to detect quasi-finiteness of an isolated surface
fiber point. -/

open Set TopologicalSpace

namespace Negativity

theorem isOpen_singleton_of_closed_and_no_generalizations
    {T : Type*} [TopologicalSpace T] [T0Space T]
    [QuasiSober T] [NoetherianSpace T]
    (p : T) (hpclosed : IsClosed ({p} : Set T))
    (hpmax : ∀ q : T, p ∈ closure ({q} : Set T) → q = p) :
    IsOpen ({p} : Set T) := by
  let Z : Set T := irreducibleComponent p
  have hZ : Z ∈ irreducibleComponents T :=
    irreducibleComponent_mem_irreducibleComponents p
  let η : T := hZ.1.genericPoint
  have hη : closure ({η} : Set T) = Z :=
    hZ.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents Z hZ)
  have hpZ : p ∈ Z := mem_irreducibleComponent
  have hηp : η = p := hpmax η (hη.symm ▸ hpZ)
  have hZeq : Z = {p} := by
    calc
      Z = closure ({η} : Set T) := hη.symm
      _ = closure ({p} : Set T) := by rw [hηp]
      _ = {p} := hpclosed.closure_eq
  obtain ⟨o, ho, hne, hsub⟩ :=
    NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent Z hZ
  have hoeq : o = {p} := by
    apply Set.Subset.antisymm
    · exact hsub.trans_eq hZeq
    · obtain ⟨q, hq⟩ := hne
      have hqp : q = p := Set.mem_singleton_iff.mp (hZeq ▸ hsub hq)
      intro r hr
      rw [Set.mem_singleton_iff] at hr
      subst r
      exact hqp ▸ hq
  exact hoeq ▸ ho

end Negativity
