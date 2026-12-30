import MiyaokaMori.Paper.S3PositiveLine.Realization.RuledSurface
import MiyaokaMori.AlgebraicGeometry.Modules.LineBundle.TrivialLineBundle

/-! Present B × ℙ¹ by its relative projective bundle ℙ(𝒪 ⊕ 𝒪).
The first projection and the section of the first summand are the
actual morphisms of this bundle. -/

open AlgebraicGeometry CategoryTheory
universe u
namespace RationalCurves.EveryPoint
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4500

variable {K : Type u} [Field K] (B : SmoothProjectiveCurve K)

abbrev trivialLine := LineBundle.trivial B.toVariety
abbrev cylinder := ruledSurface (trivialLine B)
abbrev baseMap : (cylinder B).toScheme ⟶ B.carrier := ruledSurface.π (trivialLine B)
abbrev zeroMark : B.carrier ⟶ (cylinder B).toScheme := Scheme.oSection (trivialLine B).toModules

@[reassoc]
theorem zeroMark_baseMap : zeroMark B ≫ baseMap B = 𝟙 B.carrier :=
  Scheme.oSection_comp (trivialLine B).toModules

theorem baseMap_over :
    baseMap B ≫ B.carrier ↘ Spec (CommRingCat.of K) =
      (cylinder B).toScheme ↘ Spec (CommRingCat.of K) := rfl

end
end RationalCurves.EveryPoint
