import DelPezzo.CastelnuovoDegreeOneGeometry
import DelPezzo.CastelnuovoSectionModelEuler
import DelPezzo.CastelnuovoSexticMarking
import DelPezzo.CastelnuovoSexticPresentation
import DelPezzo.CastelnuovoPrimitiveSquare

open CategoryTheory AlgebraicGeometry
open MMP.Mori (Divisor)
open AlgebraicGeometry.GenusOne (gradingK)
open Stacks.GradedSections (sectionRing)

universe u

namespace DelPezzo.CastelnuovoSurface

noncomputable section

attribute [local instance] MvPolynomial.weightedGradedAlgebra

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory Stacks.SectionRingGeometric.schemeBraidedCategory
  Stacks.SectionRingGeometric.schemePreadditive Stacks.SectionRingGeometric.schemeTensorRightAdditive
  Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections.sectionAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] (A : CastelnuovoSurface k)
variable [AlgebraicGeometry.IsProjectiveVariety k A.s] [Smooth A.s]
variable [IsLocallyNoetherian A.X] [IsNormal A.X] [CompactSpace A.X]

/-- On the minimal Castelnuovo surface of degree one the actual anticanonical
section algebra gives the weighted model. Its Euler obstruction excludes the
primitive alternative and yields a smooth rational prime of nonnegative square. -/
theorem hasCanonicalNegativeSmoothRationalPrime_of_square_eq_one (hm : A.IsMinimal)
    (K : Divisor A.X) (hK : A.IsCanonical K) (hd : A.divisorPair K K = 1) :
    A.HasCanonicalNegativeSmoothRationalPrime K := by
  classical
  by_contra hn
  obtain h | ⟨_,hamp,_,_⟩ := A.smoothRationalPrime_or_canonical_generates hm K hK
  · exact hn h
  letI : A.X.Over (Spec (.of k)) := ⟨A.s⟩
  letI : IsIntegral A.X := A.surface.1.toIsVariety.toIsIntegral
  letI : Smooth (A.X ↘ Spec (.of k)) := A.surface.2.1
  letI : IsProper (A.X ↘ Spec (.of k)) := inferInstanceAs (IsProper A.s)
  obtain ⟨R,_,hgeom⟩ := A.degreeOne_anticanonical_sectionGeometry hm K hK hd hamp hn
  let H : Divisor A.X := Finsupp.single R 1
  let L := H.divisorialSheaf
  let Y := R.idealSheaf.subscheme
  letI : Y.Over (Spec (.of k)) := ⟨R.idealSheaf.subschemeι ≫ A.s⟩
  letI : Stacks.Ample.IsInvertibleModule A.X L :=
    (MMP.Threefold.Resolution.isCartier_of_isSmoothScheme
      ((MMP.Mori.isSmoothScheme_iff A.s).2 A.surface.2.1) H).isInvertibleModule_divisorialSheaf
  obtain ⟨_,_,ha,M, hM,e,⟨D⟩,ranks⟩ := hgeom
  letI : Stacks.Ample.IsInvertibleModule Y M := hM
  letI : Nontrivial (gradingK M k 0) :=
    Module.nontrivial_of_finrank_pos (R := k) (by rw [ranks.zeroCurve]; decide)
  letI : Nontrivial (sectionRing M) := (Subtype.val_injective (p := fun a => a ∈ gradingK M k 0)).nontrivial
  obtain ⟨r⟩ := ranks.restriction
  obtain ⟨W,φ,hφ,hψ⟩ := WeightedSextic.exists_section_presentation r D
  have hEuler := hasEulerLineBundle_of_ample_section_presentation A.surface.2.2 L ha W.grading φ hφ hψ
    (by
      dsimp only
      intro hs hy dim
      letI : Smooth W.structureMap := hs
      letI : IsIntegral W.model := hy
      exact WeightedSextic.hasEulerLineBundle_of_smooth_model W dim)
  obtain ⟨I,hI,hlt⟩ := hEuler
  letI := hI
  exact hn (A.exists_smoothRationalPrime_of_euler_lt_unit hm K hK I hlt)

end

end DelPezzo.CastelnuovoSurface
