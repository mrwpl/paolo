import Negativity.ConnectedFibersIdempotentIndicator

/-!
Pulling back a global section commutes with restricting it to an open. This
explicit structure-sheaf naturality will make clopen indicators compatible
through the infinitesimal tower.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem globalSection_restrict_appTop
    {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) (e : Γ(Y, ⊤)) :
    X.presheaf.map (homOfLE le_top : f ⁻¹ᵁ U ⟶ ⊤).op (f.appTop e) =
      f.app U (Y.presheaf.map (homOfLE le_top : U ⟶ ⊤).op e) := by
  have h := f.naturality (homOfLE le_top : U ⟶ ⊤).op
  exact congrArg (fun g : Γ(Y, ⊤) ⟶ Γ(X, f ⁻¹ᵁ U) => g e) h.symm

theorem preimage_disjoint_open_cover_disj
    {X Y : Scheme.{u}} (f : X ⟶ Y) (U V : Y.Opens)
    (hdisj : U ⊓ V = ⊥) :
    (f ⁻¹ᵁ U) ⊓ (f ⁻¹ᵁ V) = ⊥ := by
  ext x
  have hx : f.base x ∉ U ⊓ V := by rw [hdisj]; simp
  simpa using hx

theorem preimage_disjoint_open_cover_top
    {X Y : Scheme.{u}} (f : X ⟶ Y) (U V : Y.Opens)
    (hcover : U ⊔ V = ⊤) :
    (f ⁻¹ᵁ U) ⊔ (f ⁻¹ᵁ V) = ⊤ := by
  ext x
  have hx : f.base x ∈ U ⊔ V := by rw [hcover]; trivial
  simpa using hx

/-- The indicator of a clopen partition pulls back to the indicator of the
preimage partition. -/
theorem disjointOpenIndicator_appTop
    {X Y : Scheme.{u}} (f : X ⟶ Y) (U V : Y.Opens)
    (hdisj : U ⊓ V = ⊥) (hcover : U ⊔ V = ⊤) :
    let U' := f ⁻¹ᵁ U
    let V' := f ⁻¹ᵁ V
    let hdisj' : U' ⊓ V' = ⊥ := preimage_disjoint_open_cover_disj f U V hdisj
    let hcover' : U' ⊔ V' = ⊤ := preimage_disjoint_open_cover_top f U V hcover
    f.appTop (disjointOpenIndicator Y U V hdisj hcover) =
      disjointOpenIndicator X U' V' hdisj' hcover' := by
  dsimp
  apply (Classical.choose_spec
    (existsUnique_globalSection_of_disjoint_open_cover X (f ⁻¹ᵁ U) (f ⁻¹ᵁ V)
      (preimage_disjoint_open_cover_disj f U V hdisj)
      (preimage_disjoint_open_cover_top f U V hcover))).2
  constructor
  · rw [globalSection_restrict_appTop, disjointOpenIndicator_restrict_left]
    exact map_one (f.app U).hom
  · rw [globalSection_restrict_appTop, disjointOpenIndicator_restrict_right]
    exact map_zero (f.app V).hom

end Negativity
