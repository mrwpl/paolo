import FanoThreefolds.PanelEPrimitiveSectionTests
import FanoThreefolds.QuadricsRegularCurve
import FanoThreefolds.IntrinsicGeneration

section
open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite Stacks.Duality
open Stacks.Ample (tensorPowModule tensorPowModuleZeroIso tensorPowModuleOneIso)

universe u
namespace FanoThreefolds.PanelE

attribute [local instance] recognitionDivisorInvertible ModuleCat.hasDerivedCategory
  _root_.SheafOfModules.hasDerivedCategory AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[instance_reducible] noncomputable local instance (X : Scheme.{u}) : MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

-- The normalized Cartier adjunction lemma in the accepted legacy module has a private name.
-- This is the same kernel declaration used by anticanonicalPairDualizing.
local elab "normalizedPolarizationCut%" : term =>
  Lean.Meta.mkConstWithFreshMVarLevels (Lean.mkPrivateNameCore
    `FanoThreefolds.GenerationSectionCurves `FanoThreefolds.normalizedCutPolarization)

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The normalized dualizing complex of every regular original anticanonical surface. -/
theorem anticanonicalMember_dualizingComplex {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [v : IsProjectiveVariety k s] [Smooth s] (dim : topologicalKrullDim X = 3)
    (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A] (anti : A ≅ sheafDual (canonicalBundle s))
    (t : A.sections) (reg : IsRegularSection _ _ t) :
    let S := zeroScheme X A (t.eval (op ⊤))
    letI : IsProper (S.subschemeι ≫ s) := properCutProjection s S
    letI : QuasiSeparated (S.subschemeι ≫ s) :=
      @AlgebraicGeometry.IsSeparated.instQuasiSeparated _ _ _ (properCutProjection s S).toIsSeparated
    Nonempty ((dualizingComplexOverField (S.subschemeι ≫ s)).obj ≅
      (DerivedCategory.singleFunctor S.subscheme.Modules (-2)).obj (SheafOfModules.unit S.subscheme.ringCatSheaf)) := by
  intro S
  let i := S.subschemeι
  let G := (Scheme.Modules.pullback i).obj A
  letI : IsProper (S.subschemeι ≫ s) := properCutProjection s S
  letI : QuasiSeparated (S.subschemeι ≫ s) :=
    @AlgebraicGeometry.IsSeparated.instQuasiSeparated _ _ _ (properCutProjection s S).toIsSeparated
  letI : Stacks.Ample.IsInvertibleModule S.subscheme G := isInvertible_pullbackObj i A
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
  letI : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated s
  letI : MMP.Mori.IsVariety k s := v.toIsVariety
  letI : SmoothOfRelativeDimension 3 s := MMP.Intersection.smoothOfRelativeDimension_of_isVariety s 3 dim
  let w := canonicalBundle s
  let inverse : w ≅ tensorPowModule X A (-1) :=
    (ρ_ w).symm ≪≫ whiskerLeftIso w (tensorPowModuleZeroIso X A).symm ≪≫
      (anticanonicalPowerCanonicalShift s dim A anti 0).some
  let ambient := (nonempty_relativeDualizingComplex_iso_and_relativeDualizingModule_iso_of_smooth s 3).1.some ≪≫
    (DerivedCategory.singleFunctor X.Modules (-3)).mapIso inverse
  let cut := normalizedPolarizationCut% s A t reg 3 (-1) ambient
  let normalized : (dualizingComplexOverField (S.subschemeι ≫ s)).obj ≅
      (DerivedCategory.singleFunctor S.subscheme.Modules (-2)).obj (tensorPowModule S.subscheme G 0) := by
    simpa only [S, i, G, show (1 : ℤ) - 3 = -2 by decide,
      show (1 : ℤ) + -1 = 0 by decide] using cut
  exact ⟨normalized ≪≫ (DerivedCategory.singleFunctor S.subscheme.Modules (-2)).mapIso
    (tensorPowModuleZeroIso _ G)⟩

/-- Adjunction for an arbitrary residual Cartier member on a surface with trivial normalized
    dualizing line. The residual polarization may differ from the first polarization. -/
theorem residualMember_dualizingSheaf {k : Type u} [Field k] {S : Scheme.{u}}
    (p : S ⟶ Spec (.of k)) [IsProper p]
    (norm : (dualizingComplexOverField p).obj ≅
      (DerivedCategory.singleFunctor S.Modules (-2)).obj (SheafOfModules.unit S.ringCatSheaf))
    (M : S.Modules) [Stacks.Ample.IsInvertibleModule S M] (z : M.sections)
    (reg : IsRegularSection _ _ z) :
    let j := (zeroScheme S M (z.eval (op ⊤))).subschemeι
    Nonempty (dualizingSheafOverField (j ≫ p) ≅ (Scheme.Modules.pullback j).obj M) := by
  intro j
  let L := (Scheme.Modules.pullback j).obj M
  letI : Stacks.Ample.IsInvertibleModule _ L := isInvertible_pullbackObj j M
  letI : CompactSpace S := QuasiCompact.compactSpace_of_compactSpace p
  letI : QuasiSeparatedSpace S := quasiSeparatedSpace_of_quasiSeparated p
  let surface := norm ≪≫ (DerivedCategory.singleFunctor S.Modules (-2)).mapIso (tensorPowModuleZeroIso S M).symm
  let cut := normalizedPolarizationCut% p M z reg 2 0 surface
  exact ⟨(DerivedCategory.homologyFunctor _ (-1)).mapIso cut ≪≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso _ (-1)).app _ ≪≫ tensorPowModuleOneIso _ L⟩

end FanoThreefolds.PanelE

end

section
open AlgebraicGeometry CategoryTheory Opposite Stacks.Duality

universe u
namespace FanoThreefolds.PanelE

attribute [local instance] recognitionDivisorInvertible ModuleCat.hasDerivedCategory
  _root_.SheafOfModules.hasDerivedCategory AlgebraicGeometry.Scheme.Modules.hasDerivedCategory
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- On a surface with trivial normalized dualizing line and vanishing irregularity, a regular
    Cartier member with scalar global functions determines the square of its polarization. -/
theorem residualMember_selfIntersection {k : Type u} [Field k] [IsAlgClosed k] {S : Scheme.{u}}
    [IsIntegral S] (p : S ⟶ Spec (.of k)) [IsProper p] (dim : topologicalKrullDim S = 2)
    (norm : (dualizingComplexOverField p).obj ≅
      (DerivedCategory.singleFunctor S.Modules (-2)).obj (SheafOfModules.unit S.ringCatSheaf))
    (van : Subsingleton (cohomologyOverField k p (SheafOfModules.unit S.ringCatSheaf) 1))
    (M : S.Modules) [Stacks.Ample.IsInvertibleModule S M] (z : M.sections) (reg : IsRegularSection _ _ z) :
    let C := zeroScheme S M (z.eval (op ⊤))
    let q := C.subschemeι ≫ p
    topologicalKrullDim C.subscheme = 1 →
    Module.finrank k (cohomologyOverField k q (SheafOfModules.unit C.subscheme.ringCatSheaf) 0) = 1 →
    selfIntersectionNumber k p (𝟙 S) 2 dim.le M =
      2 * (Module.finrank k (globalSectionsOverField k p M) : ℤ) - 4 := by
  intro C q dc one
  let j := C.subschemeι
  let L := (Scheme.Modules.pullback j).obj M
  letI : IsProper q := properCutProjection p C
  letI : Stacks.Ample.IsInvertibleModule C.subscheme L := isInvertible_pullbackObj j M
  letI := fixedConstants_iso q one
  obtain ⟨e : dualizingSheafOverField q ≅ L⟩ := residualMember_dualizingSheaf p norm M z reg
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible C.subscheme.presheaf
      C.subscheme.ringCatSheaf.2 (dualizingSheafOverField q) :=
    Stacks.UFDExtensionGlobal.isInvertible_of_iso e.symm inferInstance
  have ranks := (restriction_to_regular_member p M z reg (recognitionConstantRank p) van).2
  have genusEq := (finrank_globalSectionsOverField k q L).trans
    ((finrank_cohomologyOverField_eq_of_iso k q e.symm 0).trans
      (Stacks.Duality.finrank_cohomologyOverField_zero_dualizingSheafOverField q dc.le))
  change Module.finrank k (globalSectionsOverField k q L) + 1 = Module.finrank k (globalSectionsOverField k p M) at ranks
  have degree := (invertibleCurveDegree_eq_of_iso k q dc.le e.symm).trans
    (invertibleCurveDegree_dualizingSheafOverField_of_isInvertible k q dc.le)
  letI : Stacks.Divisors.IsEffectiveCartierDivisor C :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection S M z).2 reg
  have cut := intersectionNumber_eq_of_isEffectiveCartierDivisor k p (𝟙 S) 1 dim.le
    (fun _ => M) C dc.le ((Scheme.Modules.pullbackId S).app M ≪≫ invertibleSheafIsoZeroSchemeOfIsRegularSection M z reg)
  simp only [Category.comp_id] at cut
  change selfIntersectionNumber k p (𝟙 S) 2 dim.le M = intersectionNumber k p j 1 dc.le (fun _ => M) at cut
  rw [cut, intersectionNumber_one_eq_invertibleCurveDegree k p j dc.le M]
  change invertibleCurveDegree k q dc.le L = _
  change invertibleCurveDegree k q dc.le L = 2 * (genus q : ℤ) - 2 at degree
  omega

end FanoThreefolds.PanelE

end
