import Negativity.ConnectedFibersIdempotentFamilyNontrivial

/-!
A disconnected special fiber yields a nontrivial idempotent in the concrete
inverse limit of H⁰ on all its infinitesimal neighborhoods. No formal-functions
comparison is assumed here.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

variable (R : Type u) [CommRing R] (I : Ideal R)
variable {X : Scheme.{u}} (f : X ⟶ Spec (.of R))

theorem exists_nontrivial_idempotent_in_infinitesimalH0Limit
    (hdisc : ¬ PreconnectedSpace (infinitesimalFiber R I f 0)) :
    ∃ e : infinitesimalH0Limit R I f,
      IsIdempotentElem e ∧ e ≠ 0 ∧ e ≠ 1 := by
  let X₀ := infinitesimalFiber R I f 0
  have hclopen := (preconnectedSpace_iff_clopen (α := X₀)).not.mp hdisc
  simp only [not_forall, not_or] at hclopen
  obtain ⟨s, hs, hsne, hsnu⟩ := hclopen
  let U : X₀.Opens := ⟨s, hs.2⟩
  let V : X₀.Opens := ⟨sᶜ, hs.1.isOpen_compl⟩
  have hU : (s : Set X₀).Nonempty := Set.nonempty_iff_ne_empty.mpr hsne
  have hV : (sᶜ : Set X₀).Nonempty := Set.nonempty_compl.mpr hsnu
  letI : Nonempty U := ⟨⟨hU.choose, hU.choose_spec⟩⟩
  letI : Nonempty V := ⟨⟨hV.choose, hV.choose_spec⟩⟩
  have hdisj : U ⊓ V = ⊥ := by ext x; simp [U, V]
  have hcover : U ⊔ V = ⊤ := by ext x; simp [U, V]
  let e := infinitesimalIndicatorFamily R I f U V hdisj hcover
  refine ⟨e, infinitesimalIndicatorFamily_idempotent R I f U V hdisj hcover, ?_⟩
  exact infinitesimalIndicatorFamily_nontrivial R I f U V hdisj hcover

end Negativity
