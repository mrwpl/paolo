import Negativity.ConnectedFibersIdempotentClopen

/-!
A disconnected scheme supplies a nontrivial global idempotent.  The result
uses the actual structure sheaf, including for nonaffine proper fibers.
-/

noncomputable section

open AlgebraicGeometry TopologicalSpace

namespace Negativity

universe u

theorem exists_nontrivial_global_idempotent_of_not_preconnected
    (X : Scheme.{u}) (hX : ¬ PreconnectedSpace X) :
    ∃ e : Γ(X, ⊤), IsIdempotentElem e ∧ e ≠ 0 ∧ e ≠ 1 := by
  have hclopen := (preconnectedSpace_iff_clopen (α := X)).not.mp hX
  simp only [not_forall, not_or] at hclopen
  obtain ⟨s, hs, hsne, hsnu⟩ := hclopen
  let U : X.Opens := ⟨s, hs.2⟩
  let V : X.Opens := ⟨sᶜ, hs.1.isOpen_compl⟩
  have hU : (s : Set X).Nonempty := Set.nonempty_iff_ne_empty.mpr hsne
  have hV : (sᶜ : Set X).Nonempty := Set.nonempty_compl.mpr hsnu
  letI : Nonempty U := ⟨⟨hU.choose, hU.choose_spec⟩⟩
  letI : Nonempty V := ⟨⟨hV.choose, hV.choose_spec⟩⟩
  have hdisj : U ⊓ V = ⊥ := by ext x; simp [U, V]
  have hcover : U ⊔ V = ⊤ := by ext x; simp [U, V]
  exact hcover ▸ exists_nontrivial_idempotent_of_disjoint_open_cover X U V hdisj

end Negativity
