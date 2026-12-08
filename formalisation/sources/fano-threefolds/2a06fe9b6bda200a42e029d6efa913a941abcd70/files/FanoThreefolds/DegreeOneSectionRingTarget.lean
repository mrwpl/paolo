import FanoThreefolds.RecognitionSectionsMember
import StacksFrontier.AlgebraicGeometry.Curves.GenusOne.SectionRingData
import StacksFrontier.AlgebraicGeometry.Constructions.ProjChartPullbackCotensorator
import StacksFrontier.AlgebraicGeometry.Constructions.ProjTripleClassifyingMorphism
import StacksFrontier.AlgebraicGeometry.Constructions.GeneratingSectionsRestrict

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open AlgebraicGeometry.GenusOne (gradingK gradingKEquivSections)
open Stacks.GradedSections (sectionRing)
open Stacks.AlgebraicGeometry.ProjChartRatioPullback (pullSection)
universe u

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory Stacks.SectionRingGeometric.schemeBraidedCategory
  Stacks.SectionRingGeometric.schemePreadditive Stacks.SectionRingGeometric.schemeTensorRightAdditive
  Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections.sectionAlgebra
  Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections.globalSectionsModule
  FanoThreefolds.recognitionDivisorInvertible

namespace FanoThreefolds.PanelB.DegreeOne

/-- Frozen, literal geometric action and homogeneous principal-kernel conditions.
The map is required to be pullback on every actual tensor-power section. -/
def ExactGeometricRestriction {k : Type u} [Field k] {X Y : Scheme.{u}}
    [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    (i : Y ⟶ X) (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L]
    (N : Y.Modules) [Stacks.Ample.IsInvertibleModule Y N]
    (e : (Scheme.Modules.pullback i).obj L ≅ N) : Prop :=
  ∃ (φ : sectionRing L →ₐ[k] sectionRing N) (r : sectionRing L),
    r ∈ gradingK L k 1 ∧ r ≠ 0 ∧ φ r = 0 ∧
    (∀ n (a : gradingK L k n),
      φ a.1 = ((gradingKEquivSections N k n).symm
        ((Stacks.AmplePullbackPart1.natTensorPowCongr e n).hom.app ⊤
          (pullSection i L n (gradingKEquivSections L k n a)))).1) ∧
    (∀ n a, a ∈ gradingK L k n → φ a ∈ gradingK N k n) ∧
    (∀ n b, b ∈ gradingK N k n → ∃ a ∈ gradingK L k n, φ a = b) ∧
    (∀ n a, a ∈ gradingK L k n → r * a = 0 → a = 0) ∧
    (∀ a, a ∈ gradingK L k 0 → φ a = 0 → a = 0) ∧
    (∀ n a, a ∈ gradingK L k (n + 1) → φ a = 0 →
      ∃ b ∈ gradingK L k n, a = r * b)

/-- Two genuine section-ring restrictions on an integral degree-one regular pair,
over the original field and for the supplied actual polarization. -/
def SectionRingStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H],
    Scheme.Modules.IsAmple X H → Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H) →
    selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 1 →
    letI : X.Over (Spec (.of k)) := ⟨s⟩
    ∃ t : H.sections, t.eval (op ⊤) ≠ 0 ∧
      IsRegularSection X.sheaf.obj X.ringCatSheaf.property t ∧
      let D := zeroScheme X H (t.eval (op ⊤))
      let i := D.subschemeι
      letI : D.subscheme.Over (Spec (.of k)) := ⟨i ≫ s⟩
      let G := (Scheme.Modules.pullback i).obj H
      letI := isInvertible_pullbackObj i H
      IsIntegral D.subscheme ∧ ∃ z : G.sections, z.eval (op ⊤) ≠ 0 ∧
        IsRegularSection D.subscheme.sheaf.obj D.subscheme.ringCatSheaf.property z ∧
        (∃ b : Γ(H, ⊤), pullbackGlobalSections i H b = z.eval (op ⊤)) ∧
        let C := zeroScheme D.subscheme G (z.eval (op ⊤))
        let j := C.subschemeι
        let q := j ≫ i ≫ s
        letI : C.subscheme.Over (Spec (.of k)) := ⟨q⟩
        let N := (Scheme.Modules.pullback j).obj G
        letI := isInvertible_pullbackObj j G
        IsIntegral C.subscheme ∧ ∃ dim : topologicalKrullDim C.subscheme = 1,
          Module.finrank k (cohomologyOverField k q
            (SheafOfModules.unit C.subscheme.ringCatSheaf) 0) = 1 ∧
          genus q = 1 ∧ invertibleCurveDegree k q dim.le N = 1 ∧
          ExactGeometricRestriction (k := k) i H G (Iso.refl G) ∧
          ExactGeometricRestriction (k := k) j G N (Iso.refl N)

end FanoThreefolds.PanelB.DegreeOne


namespace FanoThreefolds.PanelBAudit

/-- Independent expansion retaining the relative third differential forms, literal
section algebras, actual pullback in every degree and both principal kernels. -/
def ExpandedDegreeOneSectionRing : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (Y : Scheme.{u})
    (f : Y ⟶ Spec (.of K)) [IsProjectiveVariety K f] [Smooth f]
    (dimY : topologicalKrullDim Y = 3) (L : Y.Modules) [Stacks.Ample.IsInvertibleModule Y L],
    Scheme.Modules.IsAmple Y L → Nonempty ((show Y.Modules from
      Stacks.SheafOfModules.dualSheaf Y.presheaf Y.ringCatSheaf.2
        (Scheme.Hom.relativeDifferentialForms f 3)) ≅ (show Y.Modules from L ⊗ L)) →
    selfIntersectionNumber K f (𝟙 Y) 3 dimY.le L = 1 →
    letI : Y.Over (Spec (.of K)) := ⟨f⟩
    ∃ firstSection : L.sections, firstSection.eval (op ⊤) ≠ 0 ∧
      IsRegularSection Y.sheaf.obj Y.ringCatSheaf.property firstSection ∧
      let firstIdeal := zeroScheme Y L (firstSection.eval (op ⊤))
      let firstInclusion := firstIdeal.subschemeι
      letI : firstIdeal.subscheme.Over (Spec (.of K)) := ⟨firstInclusion ≫ f⟩
      let surfaceLine := (Scheme.Modules.pullback firstInclusion).obj L
      letI := isInvertible_pullbackObj firstInclusion L
      IsIntegral firstIdeal.subscheme ∧ ∃ secondSection : surfaceLine.sections, secondSection.eval (op ⊤) ≠ 0 ∧
        IsRegularSection firstIdeal.subscheme.sheaf.obj firstIdeal.subscheme.ringCatSheaf.property secondSection ∧
        (∃ liftedSection : Γ(L, ⊤), pullbackGlobalSections firstInclusion L liftedSection = secondSection.eval (op ⊤)) ∧
        let curveIdeal := zeroScheme firstIdeal.subscheme surfaceLine (secondSection.eval (op ⊤))
        let curveInclusion := curveIdeal.subschemeι
        let curveToField := curveInclusion ≫ firstInclusion ≫ f
        letI : curveIdeal.subscheme.Over (Spec (.of K)) := ⟨curveToField⟩
        let curveLine := (Scheme.Modules.pullback curveInclusion).obj surfaceLine
        letI := isInvertible_pullbackObj curveInclusion surfaceLine
        IsIntegral curveIdeal.subscheme ∧ ∃ curveDimension : topologicalKrullDim curveIdeal.subscheme = 1,
          Module.finrank K (cohomologyOverField K curveToField
            (SheafOfModules.unit curveIdeal.subscheme.ringCatSheaf) 0) = 1 ∧
          genus curveToField = 1 ∧ invertibleCurveDegree K curveToField curveDimension.le curveLine = 1 ∧
          (∃ (restrictionToSurface : sectionRing L →ₐ[K] sectionRing surfaceLine) (surfaceKernel : sectionRing L),
              surfaceKernel ∈ gradingK L K 1 ∧ surfaceKernel ≠ 0 ∧ restrictionToSurface surfaceKernel = 0 ∧
              (∀ n (a : gradingK L K n),
                restrictionToSurface a.1 = ((gradingKEquivSections surfaceLine K n).symm
                  ((Stacks.AmplePullbackPart1.natTensorPowCongr (Iso.refl surfaceLine) n).hom.app ⊤
                    (pullSection firstInclusion L n (gradingKEquivSections L K n a)))).1) ∧
              (∀ n a, a ∈ gradingK L K n → restrictionToSurface a ∈ gradingK surfaceLine K n) ∧
              (∀ n b, b ∈ gradingK surfaceLine K n → ∃ a ∈ gradingK L K n, restrictionToSurface a = b) ∧
              (∀ n a, a ∈ gradingK L K n → surfaceKernel * a = 0 → a = 0) ∧
              (∀ a, a ∈ gradingK L K 0 → restrictionToSurface a = 0 → a = 0) ∧
              (∀ n a, a ∈ gradingK L K (n + 1) → restrictionToSurface a = 0 →
                ∃ b ∈ gradingK L K n, a = surfaceKernel * b)) ∧
          (∃ (restrictionToCurve : sectionRing surfaceLine →ₐ[K] sectionRing curveLine) (curveKernel : sectionRing surfaceLine),
              curveKernel ∈ gradingK surfaceLine K 1 ∧ curveKernel ≠ 0 ∧ restrictionToCurve curveKernel = 0 ∧
              (∀ n (a : gradingK surfaceLine K n),
                restrictionToCurve a.1 = ((gradingKEquivSections curveLine K n).symm
                  ((Stacks.AmplePullbackPart1.natTensorPowCongr (Iso.refl curveLine) n).hom.app ⊤
                    (pullSection curveInclusion surfaceLine n (gradingKEquivSections surfaceLine K n a)))).1) ∧
              (∀ n a, a ∈ gradingK surfaceLine K n → restrictionToCurve a ∈ gradingK curveLine K n) ∧
              (∀ n b, b ∈ gradingK curveLine K n → ∃ a ∈ gradingK surfaceLine K n, restrictionToCurve a = b) ∧
              (∀ n a, a ∈ gradingK surfaceLine K n → curveKernel * a = 0 → a = 0) ∧
              (∀ a, a ∈ gradingK surfaceLine K 0 → restrictionToCurve a = 0 → a = 0) ∧
              (∀ n a, a ∈ gradingK surfaceLine K (n + 1) → restrictionToCurve a = 0 →
                ∃ b ∈ gradingK surfaceLine K n, a = curveKernel * b))

set_option maxRecDepth 12000 in
example : PanelB.DegreeOne.SectionRingStatement.{u} = ExpandedDegreeOneSectionRing.{u} := rfl

end FanoThreefolds.PanelBAudit
