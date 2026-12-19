import FanoThreefolds.IntrinsicGeneration

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
namespace FanoThreefolds

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] recognitionDivisorInvertible

/-- On a proper genus-one curve with scalar constants and trivial dualizing
sheaf, an ample line bundle of degree at least three separates every length-two
subscheme. The curve may be reducible or nonreduced. -/
theorem genusOne_separates_of_three_le_degree {k : Type u} [Field k] {C : Scheme.{u}}
    (f : C ⟶ Spec (.of k)) [IsProper f] (hd : topologicalKrullDim C = 1)
    (constants : Module.finrank k (cohomologyOverField k f (SheafOfModules.unit C.ringCatSheaf) 0) = 1)
    (genusOne : genus f = 1)
    (dual : Nonempty (Stacks.Duality.dualizingSheafOverField f ≅ SheafOfModules.unit C.ringCatSheaf))
    (L : C.Modules) [Stacks.Ample.IsInvertibleModule C L] (ample : Scheme.Modules.IsAmple C L)
    (degree : 3 ≤ invertibleCurveDegree k f hd.le L) : SurjectsOnDegreeTwo f L := by
  letI := fixedConstants_iso f constants
  let S : CohenMacaulayCurveSituation := { k := k, X := C, f := f, dimension_one := hd }
  apply S.surjectsOnDegreeTwo_of_forall_isZero_cohomology_idealTwist L
  intro Z hz _ lengthTwo
  letI : (S.idealSheafModule Z).IsCoherent := S.isCoherent_idealSheafModule Z
  let g := Stacks.IdealSheafSequence.divisorIdealMap Z
  have mono : Mono g := inferInstanceAs (Mono (kernel.ι (Stacks.IdealSheafSequence.divisorQuotientMap Z)))
  change genus S.f = 1 at genusOne
  change 3 ≤ invertibleCurveDegree S.k S.f S.dimension_one.le L at degree
  apply @fixedCurve_idealTwist_H1_zero S.k _ S.X S.f _ S.dimension_one.le constants dual L _ ample
    (by omega) (S.idealSheafModule Z) (S.isCoherent_idealSheafModule Z) g mono
  · change -2 ≤ eulerCharacteristic S.k S.f (S.idealSheafModule Z)
    rw [S.eulerCharacteristic_idealSheafModule Z hz, genusOne, lengthTwo]
    decide
  · change 0 < @eulerCharacteristic S.k _ S.X S.f _ (S.idealTwist Z L)
      (fixedTest_idealTwistCoherent S L Z)
    rw [fixedTest_twistedIdealEuler S L Z hz, genusOne, lengthTwo]
    omega

end FanoThreefolds
