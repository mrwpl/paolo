import Mathlib.Topology.Constructible
import Mathlib.Topology.Irreducible

/-! The constructibility step of the manuscript. In an irreducible space,
a constructible subset has a nonempty open either inside it or inside its
complement. Density excludes the latter. This is independent of any
bend-and-break existence theorem. -/

open TopologicalSpace Topology
namespace RationalCurves.JetAlgebra
noncomputable section
variable {T : Type*} [TopologicalSpace T] [IrreducibleSpace T]

theorem constructible_open_or_complement {S : Set T} (hS : IsConstructible S) :
    (∃ U : Set T, IsOpen U ∧ U.Nonempty ∧ U ⊆ S) ∨
      (∃ U : Set T, IsOpen U ∧ U.Nonempty ∧ U ⊆ Sᶜ) := by
  classical
  induction hS using IsConstructible.empty_union_induction with
  | open_retrocompact U hU _ =>
    by_cases hn : U.Nonempty
    · exact Or.inl ⟨U,hU,hn,Set.Subset.rfl⟩
    · right
      refine ⟨Set.univ,isOpen_univ,Set.univ_nonempty,?_⟩
      rw [Set.not_nonempty_iff_eq_empty.mp hn]
      simp
  | union S hS W hW ihS ihW =>
    rcases ihS with ⟨U,hU,hn,hUS⟩ | ⟨U,hU,hn,hUS⟩
    · exact Or.inl ⟨U,hU,hn,fun _ hx => Or.inl (hUS hx)⟩
    · rcases ihW with ⟨V,hV,hm,hVW⟩ | ⟨V,hV,hm,hVW⟩
      · exact Or.inl ⟨V,hV,hm,fun _ hx => Or.inr (hVW hx)⟩
      · right
        refine ⟨U ∩ V,hU.inter hV,nonempty_preirreducible_inter hU hV hn hm,?_⟩
        intro x hx hmem
        exact hmem.elim (hUS hx.1) (hVW hx.2)
  | compl S hS ih =>
    rcases ih with h | h
    · exact Or.inr (by simpa only [compl_compl] using h)
    · exact Or.inl h

theorem dense_constructible_contains_open {S : Set T} (hS : IsConstructible S) (hd : Dense S) :
    ∃ U : Set T, IsOpen U ∧ U.Nonempty ∧ U ⊆ S := by
  rcases constructible_open_or_complement hS with h | ⟨U,hU,hn,hUS⟩
  · exact h
  · obtain ⟨x,hxU,hxS⟩ := hd.inter_open_nonempty U hU hn
    exact False.elim (hUS hxU hxS)

end
end RationalCurves.JetAlgebra
