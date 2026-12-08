import FanoThreefolds.IntrinsicGeneration
import StacksFrontier.AlgebraicGeometry.Variety.SeparatingPointsTangentVectors.Canonical

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace FanoThreefolds

attribute [local instance] recognitionDivisorInvertible
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A closed point imposes one independent condition on an ample invertible sheaf
of degree at least two on a proper genus-one curve with trivial dualizing sheaf
and scalar constants. This includes nonreduced curves. -/
theorem genusOne_generates_of_two_le_degree {k : Type u} [Field k] [IsAlgClosed k]
    {C : Scheme.{u}} (f : C ⟶ Spec (.of k)) [IsProper f] (dim : topologicalKrullDim C = 1)
    (constants : Module.finrank k (cohomologyOverField k f (SheafOfModules.unit C.ringCatSheaf) 0) = 1)
    (genusOne : genus f = 1)
    (dual : Nonempty (Stacks.Duality.dualizingSheafOverField f ≅ SheafOfModules.unit C.ringCatSheaf))
    (L : C.Modules) [Stacks.Ample.IsInvertibleModule C L] (ample : Scheme.Modules.IsAmple C L)
    (degree : 2 ≤ invertibleCurveDegree k f dim.le L) :
    Stacks.ProjectiveFromSections.GeneratesStalks (id : Γ(L, ⊤) → Γ(L, ⊤)) := by
  classical
  letI := fixedConstants_iso f constants
  let S : CohenMacaulayCurveSituation := { k := k, X := C, f := f, dimension_one := dim }
  apply generatesStalks_of_forall_isClosed_exists_mem_nonvanishingLocus f L id
  intro x hx
  let p : Spec (.of k) ⟶ S.X := pointOfClosedPoint S.f x hx
  have triangle : p ≫ S.f = 𝟙 _ := pointOfClosedPoint_comp S.f x hx
  letI : IsClosedImmersion p := isClosedImmersion_of_comp_eq_id S.f p triangle
  have lengthOne : IsZeroDimensionalOfDegree (p ≫ S.f) 1 := by
    rw [triangle]
    exact ⟨topologicalKrullDim_zero_of_discreteTopology _, finrank_globalSections_eq_one k (𝟙 _)⟩
  obtain ⟨dimP, len⟩ := S.subschemeDegree_ker_eq_of_isZeroDimensionalOfDegree p lengthOne
  let Z := p.ker
  letI : (S.idealSheafModule Z).IsCoherent := S.isCoherent_idealSheafModule Z
  letI : (S.idealTwist Z L).IsCoherent := fixedTest_idealTwistCoherent S L Z
  change S.subschemeDegree Z = 1 at len
  change genus S.f = 1 at genusOne
  change 2 ≤ invertibleCurveDegree S.k S.f S.dimension_one.le L at degree
  let g := Stacks.IdealSheafSequence.divisorIdealMap Z
  have mon : Mono g := inferInstanceAs (Mono (kernel.ι (Stacks.IdealSheafSequence.divisorQuotientMap Z)))
  have vanish : IsZero (cohomologyOverField S.k S.f (S.idealTwist Z L) 1) := by
    apply @fixedCurve_idealTwist_H1_zero S.k _ S.X S.f _ S.dimension_one.le constants dual L _ ample
      degree (S.idealSheafModule Z) (S.isCoherent_idealSheafModule Z) g mon
    · change -2 ≤ @eulerCharacteristic S.k _ S.X S.f _ (S.idealSheafModule Z) (S.isCoherent_idealSheafModule Z)
      rw [S.eulerCharacteristic_idealSheafModule Z dimP, genusOne, len]
      decide
    · change 0 < @eulerCharacteristic S.k _ S.X S.f _ (S.idealTwist Z L) (fixedTest_idealTwistCoherent S L Z)
      rw [fixedTest_twistedIdealEuler S L Z dimP, genusOne, len]
      omega
  have onto := CohenMacaulayCurveSituation.surjective_cohomologyOverFieldMap_g_of_isZero (S := S)
    (S.shortExact_idealTwistι_subschemeRestrictionπ Z L) 0 vanish
  have eval : Function.Surjective ((S.subschemeRestrictionπ Z L).val.app (op ⊤)) := by
    intro y
    obtain ⟨a, ha⟩ := onto ((cohomologyOverFieldZeroEquivSections S.k S.f _).symm y)
    refine ⟨cohomologyOverFieldZeroEquivSections S.k S.f L a, ?_⟩
    have eq := cohomologyOverFieldZeroEquivSections_cohomologyOverFieldMap S.k S.f
      (S.subschemeRestrictionπ Z L) a
    rw [ha] at eq
    exact eq.symm.trans (Equiv.apply_symm_apply _ y)
  have cover : Function.Surjective (pullbackSectionTop p L) := by
    rw [← Scheme.Hom.toImage_imageι p]
    exact surjective_pullbackSectionTop_comp_of_isIso _ _ L (S.surjective_pullbackSectionTop_subschemeι Z L eval)
  let T := (Scheme.Modules.pullback p).obj L
  letI : Stacks.Ample.IsInvertibleModule (Spec (.of k)) T := isInvertible_pullbackObj p L
  let z := IsLocalRing.closedPoint k
  obtain ⟨b, hb⟩ := exists_mem_nonvanishingLocus_of_subsingleton T z
  obtain ⟨a, ha⟩ := cover b
  have pb : z ∈ Stacks.Ample.nonvanishingLocus T (pullbackSectionTop p L a) := by
    rw [ha]
    exact hb
  have atPoint := (Stacks.NonvanishingPullback.mem_nonvanishingLocus_pullback_iff p L a z).mp pb
  refine ⟨a, ?_⟩
  change p z ∈ Stacks.Ample.nonvanishingLocus L a at atPoint
  simpa only [p, pointOfClosedPoint_apply, id_eq] using atPoint

end FanoThreefolds
