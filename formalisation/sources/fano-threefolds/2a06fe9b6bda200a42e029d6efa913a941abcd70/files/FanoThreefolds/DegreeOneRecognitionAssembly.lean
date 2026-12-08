import FanoThreefolds.DegreeOneRecognitionTarget
import FanoThreefolds.DegreeOnePolarizedProj

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open AlgebraicGeometry.GenusOne (gradingK)
open FanoThreefolds.DegreeOneResume FanoThreefolds.DegreeOnePreparation

universe u
namespace FanoThreefolds.PanelB.DegreeOne

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory Stacks.SectionRingGeometric.schemeBraidedCategory
  Stacks.SectionRingGeometric.schemePreadditive Stacks.SectionRingGeometric.schemeTensorRightAdditive
  Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections.sectionAlgebra
  Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections.globalSectionsModule
  FanoThreefolds.recognitionDivisorInvertible

attribute [local instance] MvPolynomial.weightedGradedAlgebra

private theorem restriction_of_exact {k : Type u} [Field k] {X Y : Scheme.{u}}
    [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))] {i : Y ⟶ X}
    {L : X.Modules} [Stacks.Ample.IsInvertibleModule X L]
    {N : Y.Modules} [Stacks.Ample.IsInvertibleModule Y N]
    {e : (Scheme.Modules.pullback i).obj L ≅ N} (exactness : ExactGeometricRestriction (k := k) i L N e) :
    Nonempty (RegularHyperplaneRestriction (gradingK L k) (gradingK N k)) := by
  obtain ⟨φ,r,hr,_,zero,_,graded,onto,regular,zeroKer,divisible⟩ := exactness
  exact ⟨⟨φ,r,hr,zero,graded,onto,regular,zeroKer,divisible⟩⟩

/-- Intrinsic recognition of the polarized degree-one threefold over its original field. -/
theorem intrinsicDegreeOneRecognitionStatement_proved :
    IntrinsicDegreeOneRecognitionStatement.{u} := by
  intro k _ _ _ X s _ _ hd H _ _ ample _ square cube
  constructor
  · have count := indexTwoSectionCount s hd H ample square
    rw [cube] at count
    omega
  letI : X.Over (Spec (.of k)) := ⟨s⟩
  letI : IsProper (X ↘ Spec (.of k)) := inferInstanceAs (IsProper s)
  let sq := square.map (fun e => e ≪≫ (Stacks.TensorSheafSpellingIso.monoidalTensorIso X H H).symm)
  obtain ⟨t,_,_,integralD,z,_,_,_,integralC,dimC,constants,hg,degree,exactH,exactG⟩ :=
    sectionRingStatement_proved k X s hd H ample sq cube
  let D := zeroScheme X H (t.eval (op ⊤))
  let i := D.subschemeι
  let G := (Scheme.Modules.pullback i).obj H
  letI : D.subscheme.Over (Spec (.of k)) := ⟨i ≫ s⟩
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj i H
  letI : IsIntegral D.subscheme := integralD
  let C := zeroScheme D.subscheme G (z.eval (op ⊤))
  let j := C.subschemeι
  let N := (Scheme.Modules.pullback j).obj G
  let q := j ≫ i ≫ s
  letI : C.subscheme.Over (Spec (.of k)) := ⟨q⟩
  letI : Stacks.Ample.IsInvertibleModule C.subscheme N := isInvertible_pullbackObj j G
  letI : IsIntegral C.subscheme := integralC
  letI : IsProper q := inferInstanceAs (IsProper (C.subschemeι ≫ D.subschemeι ≫ s))
  letI : IsCurve k q := (isCurve_iff k q).mpr ⟨{
    toIsIntegral := integralC
    toIsSeparated := IsProper.toIsSeparated (f := q)
    toLocallyOfFiniteType := IsProper.toLocallyOfFiniteType (f := q)
    toQuasiCompact := ⟨fun _ _ hU => q.isProperMap.isCompact_preimage hU⟩ }, dimC⟩
  letI : IsProper (C.subscheme ↘ Spec (.of k)) := inferInstanceAs (IsProper q)
  letI : IsCurve k (C.subscheme ↘ Spec (.of k)) := inferInstanceAs (IsCurve k q)
  obtain ⟨data⟩ := actual_degreeOne_sectionRingData (k := k) hg N degree
  have h0 : Module.finrank k (structureSheafCohomology q 0) = 1 :=
    (structureSheafCohomologyIsoCohomologyOverField k q 0).toLinearEquiv.finrank_eq.trans constants
  letI : Nontrivial (Stacks.GradedSections.sectionRing N) :=
    GenusOne.nontrivial_sectionRing (k := k) h0 N
  obtain ⟨h⟩ := restriction_of_exact (k := k) (i := i) (L := H) (N := G) (e := Iso.refl G) exactH
  obtain ⟨g⟩ := restriction_of_exact (k := k) (i := j) (L := G) (N := N) (e := Iso.refl N) exactG
  obtain ⟨W,hc,hm,e,hf,he⟩ := presentation_of_two_restrictions h g data
  obtain ⟨jX,triangle,twist⟩ := exists_iso_proj_of_ample_section_presentation (k := k) H
    ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X H).mp ample) W.grading e hf he
  have tr : jX.hom ≫ W.toSpec = s := triangle
  have sm : Smooth W.toSpec := by
    rw [show W.toSpec = jX.inv ≫ s by rw [← tr,jX.inv_hom_id_assoc]]
    infer_instance
  exact ⟨W,⟨hc,hm,sm⟩,jX,tr,twist⟩

end FanoThreefolds.PanelB.DegreeOne
