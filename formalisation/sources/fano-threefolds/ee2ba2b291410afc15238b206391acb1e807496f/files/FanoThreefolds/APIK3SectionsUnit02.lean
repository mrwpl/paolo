import FanoThreefolds.APIK3SectionsTarget
import FanoThreefolds.PanelEResidualGeneration
import FanoThreefolds.PanelEResidualProperCentreVariety

open AlgebraicGeometry CategoryTheory Opposite Stacks.Duality

universe u
namespace FanoThreefolds.PanelE.API20261207

attribute [local instance] recognitionDivisorInvertible ModuleCat.hasDerivedCategory
  _root_.SheafOfModules.hasDerivedCategory AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

/-- Identify the top forms on the smooth surface by taking degree `-2` homology
of its two normalized dualizing-complex descriptions. -/
theorem smooth_member_top_forms {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s] (dim : topologicalKrullDim X = 3)
    (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A] (anti : A ≅ sheafDual (canonicalBundle s))
    (t : A.sections) (reg : IsRegularSection _ _ t) :
    let D := zeroScheme X A (t.eval (op ⊤))
    let q := D.subschemeι ≫ s
    IsIntegral D.subscheme → Smooth q → topologicalKrullDim D.subscheme = 2 →
      Nonempty (Scheme.Hom.relativeDifferentialForms q 2 ≅ SheafOfModules.unit D.subscheme.ringCatSheaf) := by
  intro D q intD sm dimD
  letI : IsIntegral D.subscheme := intD
  letI : Smooth q := sm
  letI proper : IsProper q := properCutProjection s D
  letI : QuasiSeparated q := @AlgebraicGeometry.IsSeparated.instQuasiSeparated _ _ q proper.toIsSeparated
  letI variety : IsVariety k q := isVariety_of_integral_proper q intD proper
  letI : MMP.Mori.IsVariety k q := variety
  letI : SmoothOfRelativeDimension 2 q := MMP.Intersection.smoothOfRelativeDimension_of_isVariety q 2 dimD
  letI : CompactSpace D.subscheme := @QuasiCompact.compactSpace_of_compactSpace _ _ q
    variety.toQuasiCompact PrimeSpectrum.compactSpace
  letI : QuasiSeparatedSpace D.subscheme := quasiSeparatedSpace_of_quasiSeparated q
  let single := DerivedCategory.singleFunctor D.subscheme.Modules (-2)
  let forms := Scheme.Hom.relativeDifferentialForms q 2
  let O := SheafOfModules.unit D.subscheme.ringCatSheaf
  let smoothIso : (dualizingComplexOverField q).obj ≅ single.obj forms :=
    (nonempty_relativeDualizingComplex_iso_and_relativeDualizingModule_iso_of_smooth q 2).1.some
  let cutIso : (dualizingComplexOverField q).obj ≅ single.obj O :=
    (anticanonicalMember_dualizingComplex s dim A anti t reg).some
  let comparison := DerivedCategory.singleFunctorCompHomologyFunctorIso D.subscheme.Modules (-2)
  exact ⟨(comparison.app forms).symm ≪≫
    (DerivedCategory.homologyFunctor _ (-2)).mapIso (smoothIso.symm ≪≫ cutIso) ≪≫ comparison.app O⟩

end FanoThreefolds.PanelE.API20261207
