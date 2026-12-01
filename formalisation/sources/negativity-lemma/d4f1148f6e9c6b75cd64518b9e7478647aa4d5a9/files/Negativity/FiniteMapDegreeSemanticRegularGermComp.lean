import Negativity.FiniteMapDegreeSemanticStalkField
import Negativity.CechPullback

/-! Functoriality of the actual regular-germ pullback used in Cartier
transition coefficients. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem regularGermImage_comp_dominant
    {C B Y : Scheme.{u}} [IsIntegral C] [IsIntegral B] [IsIntegral Y]
    (f : C ⟶ B) (i : B ⟶ Y)
    (hmap : f.base (genericPoint C) = genericPoint B)
    (x : C) (U : Y.Opens)
    (hB : i.base (f.base x) ∈ U)
    (hC : (f ≫ i).base x ∈ U)
    (a : Γ(Y, U)) :
    dominantFunctionFieldHom f hmap
      (regularGermImage i (f.base x) U hB a) =
      regularGermImage (f ≫ i) x U hC a := by
  unfold regularGermImage
  rw [dominantFunctionFieldHom_stalk_apply f hmap x]
  rw [Scheme.Hom.stalkMap_comp]
  rfl

end Negativity
