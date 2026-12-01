import Negativity.ConnectedFibersIdempotentGluing

/-!
The canonical idempotent section of a clopen partition. Its defining
restrictions make later functorial comparisons unambiguous.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

variable (X : Scheme.{u}) (U V : X.Opens)
variable (hdisj : U ⊓ V = ⊥) (hcover : U ⊔ V = ⊤)

noncomputable def disjointOpenIndicator : Γ(X, ⊤) :=
  Classical.choose (existsUnique_globalSection_of_disjoint_open_cover X U V hdisj hcover)

theorem disjointOpenIndicator_restrict_left :
    X.presheaf.map (homOfLE le_top : U ⟶ ⊤).op
      (disjointOpenIndicator X U V hdisj hcover) = 1 :=
  (Classical.choose_spec
    (existsUnique_globalSection_of_disjoint_open_cover X U V hdisj hcover)).1.1

theorem disjointOpenIndicator_restrict_right :
    X.presheaf.map (homOfLE le_top : V ⟶ ⊤).op
      (disjointOpenIndicator X U V hdisj hcover) = 0 :=
  (Classical.choose_spec
    (existsUnique_globalSection_of_disjoint_open_cover X U V hdisj hcover)).1.2

theorem disjointOpenIndicator_idempotent :
    IsIdempotentElem (disjointOpenIndicator X U V hdisj hcover) := by
  let e := disjointOpenIndicator X U V hdisj hcover
  apply (Classical.choose_spec
    (existsUnique_globalSection_of_disjoint_open_cover X U V hdisj hcover)).2
  constructor
  · simp [map_mul, disjointOpenIndicator_restrict_left]
  · simp [map_mul, disjointOpenIndicator_restrict_right]

end Negativity
