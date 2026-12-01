import Negativity.PushforwardSemanticCodimOneLocalIso
import Negativity.PushforwardSemanticLocalOrdinary

/-! Ordinary Weil pushforward of a proper birational map between integral
normal schemes preserves each coefficient above a codimension-one image. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem pushforwardCycle_apply_codimOne_birational
    {Y X : Scheme.{u}} [IsIntegral Y] [IsIntegral X]
    [IsLocallyNoetherian X]
    (hnormal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (f : Y ⟶ X) [IsProper f] (hf : IsBirationalMorphism f)
    (D : QWeilDivisor Y) (y : Y)
    (hx : coheight (f.base y) = 1) :
    (pushforwardCycle f D) (f.base y) = (D : AlgebraicCycle Y ℚ) y := by
  obtain ⟨W, _, hyW, hIso⟩ :=
    birationalMorphism_codimOne_exists_affineIsoNeighborhood hnormal f hf (f.base y) hx
  letI : IsIso (f ∣_ W) := hIso
  exact pushforwardCycle_apply_on_isomorphism_neighborhood f W D y hyW

end Negativity
