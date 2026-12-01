import Negativity.PushforwardSemanticLocalIso

/-! Codimension is preserved wherever a scheme morphism is an isomorphism
over a target open neighborhood. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem coheight_eq_of_isIso_morphismRestrict
    {Y X : Scheme.{u}} (f : Y ⟶ X) (V : X.Opens)
    [IsIso (f ∣_ V)] (y : Y) (hy : f.base y ∈ V) :
    Order.coheight y = Order.coheight (f.base y) := by
  let yv : f ⁻¹ᵁ V := ⟨y, hy⟩
  have hsource := coheight_eq_of_isOpenImmersion
    ((f ⁻¹ᵁ V).ι) (x := yv)
  have hmiddle := coheight_eq_of_isOpenImmersion
    (f ∣_ V) (x := yv)
  have htarget := coheight_eq_of_isOpenImmersion
    V.ι (x := (f ∣_ V) yv)
  have h := hsource.trans hmiddle.symm
  have h' := h.trans htarget.symm
  change Order.coheight y = Order.coheight (((f ∣_ V) yv).1) at h'
  have heq : ((f ∣_ V) yv).1 = f.base y :=
    morphismRestrict_base_coe f V yv
  rw [heq] at h'
  exact h'

end Negativity
