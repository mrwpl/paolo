import DelPezzo.CastelnuovoDegreeOnePoint
import DelPezzo.CastelnuovoDegreeOneRing
import StacksFrontier.AlgebraicGeometry.Curves.GenusOne.PointDivisor
import StacksFrontier.AlgebraicGeometry.Curves.GenusOne.SectionRingData
import StacksFrontier.AlgebraicGeometry.AmpleDegreeCriterion.CurveInputs
import StacksFrontier.AlgebraicGeometry.CurveEulerBridge.Basic
import StacksFrontier.AlgebraicGeometry.PowerFamilyBridge.Ample

open CategoryTheory AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.GenusOne
open Stacks.Divisors
open Stacks.TensorPowers (natTensorPow)
open Stacks.GradedSections (sectionRing)

universe u

namespace DelPezzo

noncomputable section

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory Stacks.SectionRingGeometric.schemeBraidedCategory
  Stacks.SectionRingGeometric.schemePreadditive Stacks.SectionRingGeometric.schemeTensorRightAdditive
  Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections.sectionAlgebra

/-- The k-section algebra of a degree-one polarization on an integral genus-one curve
admits the native genus-one valuation data after identifying the bundle with its actual
regular rational point divisor. No smoothness assumption on the curve is needed. -/
theorem exists_degreeOne_sectionRingData {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsCurve k (X ↘ Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (hg : genus (X ↘ Spec (.of k)) = 1) (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L]
    (hd : invertibleCurveDegree k (X ↘ Spec (.of k))
      (IsCurve.topologicalKrullDim_eq_one (f := X ↘ Spec (.of k))).le L = 1) :
    ∃ (M : X.Modules) (_ : Stacks.Ample.IsInvertibleModule X M), Nonempty (L ≅ M) ∧
      Nonempty (Stacks.GenusOneSectionRing.Data (gradingK M k) 1) := by
  let f := X ↘ Spec (.of k)
  let dimX := (IsCurve.topologicalKrullDim_eq_one (f := f)).le
  letI : IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop) :=
    isIso_globalSections_of_invertibleCurveDegree_eq_one f dimX L hd
  obtain ⟨p, hp, hc, hI, hreg, ⟨e⟩⟩ := exists_point_polarization_of_genusOne_degreeOne f hg L hd
  let I := Scheme.IdealSheafData.vanishingIdeal (⟨{point p}, hc⟩ : Closeds X)
  letI : IsEffectiveCartierDivisor (I^1) := by simpa only [pow_one] using hI
  letI : IsDiscreteValuationRing (X.presheaf.stalk (point p)) :=
    ((isEffectiveCartierDivisor_closedPoint_tfae_of_isCurve k f hc).out 1 3).mp hreg
  let M := modulesInvertibleSheaf (I^1)
  let eM : L ≅ M := e ≪≫ eqToIso (congrArg modulesInvertibleSheaf (pow_one I).symm)
  letI : Stacks.Ample.IsInvertibleModule X M := isInvertibleModule_modulesInvertibleSheaf _
  have hdM : invertibleCurveDegree k f dimX M = 1 :=
    (invertibleCurveDegree_eq_of_iso k f dimX eM).symm.trans hd
  have dims (m : ℕ) (hm : 1 ≤ m) : Module.finrank k (gradingK M k m) = m := by
    let T := natTensorPow M m
    letI : Stacks.Ample.IsInvertibleModule X T := Stacks.SectionProduct.isInvertibleModule_natTensorPow M m
    have deg : invertibleCurveDegree k f dimX T = m := by
      let ep := Stacks.PowerFamilyBridge.invertibleTensorPowerModuleIso X M (m : ℤ) ≪≫
        (Stacks.AmplePullbackPart1.natTensorPowIsoTensorPowModule X M m).symm
      rw [← invertibleCurveDegree_eq_of_iso k f dimX ep,
        invertibleCurveDegree_tensorPower_eq_mul_of_isCurve, hdM, mul_one]
    have hT : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property T :=
      inferInstanceAs (Stacks.Ample.IsInvertibleModule X T)
    have hvan := isZero_cohomologyOverField_one_of_two_mul_genus_sub_one_le_invertibleCurveDegree
      k f T hT (by rw [hg, deg]; omega)
    letI := ModuleCat.subsingleton_of_isZero hvan
    have rr := finrank_sub_finrank_eq_invertibleCurveDegree_add_genus k f dimX T
    have h₁ : Module.finrank k (cohomologyOverField k f T 1) = 0 :=
      Module.finrank_zero_of_subsingleton
    rw [h₁, Nat.cast_zero, sub_zero, hg, deg] at rr
    rw [finrank_gradingK]
    exact_mod_cast (show (Module.finrank k (cohomologyOverField k f T 0) : ℤ) = m by omega)
  have hsurj : Function.Surjective (Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections.baseRingHom k X) :=
    (ConcreteCategory.bijective_of_isIso ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop)).2
  refine ⟨M, inferInstance, ⟨eM⟩, ⟨sectionRingData M (point p) k
    (exists_sub_Γgerm_mem_maximalIdeal f p hp) hsurj (pointSection hc 1)
    (mem_nonvanishingOpen_pointSection hc 1 (by decide)) (sectionOrd_pointSection hc 1) ?_ ?_ ?_⟩⟩
  · intro m
    letI := Stacks.SectionProduct.isInvertibleModule_natTensorPow M m
    letI := Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_of_isFiniteLocallyFreeOfRank
      k f (natTensorPow M m) 1
    letI := finiteDimensional_cohomologyOverField_of_isProper k f (natTensorPow M m) 0
    exact finiteDimensional_gradingK M k m
  · intro m hm
    rw [dims m hm, one_mul]
  · exact ⟨1, fun m hm => by rw [dims m hm, one_mul]⟩

end

end DelPezzo
