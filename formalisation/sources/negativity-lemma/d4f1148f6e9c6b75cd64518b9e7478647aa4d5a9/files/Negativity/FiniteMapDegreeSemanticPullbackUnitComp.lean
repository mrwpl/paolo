import Negativity.FiniteMapDegreeSemanticRegularGermComp

/-! Functoriality of the canonical pullback value of a regular rational
unit. This preserves the project's choice-independent Cartier transition
construction, including curves contained in the divisor support. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem pullbackRegularUnitAt_comp_dominant
    {C B Y : Scheme.{u}} [IsIntegral C] [IsIntegral B] [IsIntegral Y]
    (f : C ⟶ B) (i : B ⟶ Y)
    (hmap : f.base (genericPoint C) = genericPoint B)
    (x : C) (h : Y.functionField)
    (hhB : IsRegularUnitAt h (i.base (f.base x)))
    (hhC : IsRegularUnitAt h ((f ≫ i).base x)) :
    dominantFunctionFieldHom f hmap
      (pullbackRegularUnitAt i (f.base x) h hhB) =
      pullbackRegularUnitAt (f ≫ i) x h hhC := by
  obtain ⟨U, hyB, a, ha, hrational, heqB⟩ :=
    pullbackRegularUnitAt_spec i (f.base x) h hhB
  have hyC : (f ≫ i).base x ∈ U := by simpa using hyB
  have hspec : IsPullbackRegularUnitValue (f ≫ i) x h
      (dominantFunctionFieldHom f hmap
        (pullbackRegularUnitAt i (f.base x) h hhB)) := by
    refine ⟨U, hyC, a, ha, hrational, ?_⟩
    rw [heqB]
    exact regularGermImage_comp_dominant f i hmap x U hyB hyC a
  exact ((existsUnique_pullbackRegularUnitValue (f ≫ i) x hhC).unique
    (pullbackRegularUnitAt_spec (f ≫ i) x h hhC) hspec).symm

end Negativity
