import FanoThreefolds.RecognitionProposal
import StacksFrontier.AlgebraicGeometry.Curves.GenusZeroPositiveDegree.ProjectiveLineCharacterization
import StacksFrontier.AlgebraicGeometry.Curves.LargeDegreeVanishing
import StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.VeryAmpleLargeDegree

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u
namespace FanoThreefolds

/-- Sections separate each degree-two test that factors through an integral curve
whose polarization has degree at least twice the genus plus one, provided the
sections of that curve lift. The curve may depend on the scheme-theoretic test. -/
theorem recognitionSeparates_of_integralSectionCurves
    {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (curves : ∀ (Z : Scheme.{u}) (r : Z ⟶ X), IsClosedImmersion r →
      IsZeroDimensionalOfDegree (r ≫ s) 2 →
      ∃ (C : X.IdealSheafData) (dimC : topologicalKrullDim C.subscheme = 1),
        IsIntegral C.subscheme ∧
        2 * (genus (C.subschemeι ≫ s) : ℤ) + 1 ≤
          invertibleCurveDegree k (C.subschemeι ≫ s) dimC.le
            ((Scheme.Modules.pullback C.subschemeι).obj H) ∧
        Function.Surjective (pullbackSectionTop C.subschemeι H) ∧
        ∃ g : Z ⟶ C.subscheme, g ≫ C.subschemeι = r) :
    SurjectsOnDegreeTwo s H := by
  intro Z r hr hZ
  obtain ⟨C, dimC, hC, hdeg, hlift, g, htriangle⟩ := curves Z r hr hZ
  let i := C.subschemeι
  let t := i ≫ s
  let L := (Scheme.Modules.pullback i).obj H
  letI : IsIntegral C.subscheme := hC
  letI : IsProper t := inferInstanceAs (IsProper (C.subschemeι ≫ s))
  letI : IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ t.appTop) :=
    isIso_globalSections_of_finrank_eq_one t (finrank_globalSections_eq_one k t)
  let situation : CohenMacaulayCurveSituation.{u} :=
    { k := k, X := C.subscheme, f := t, dimension_one := dimC }
  have sep : SurjectsOnDegreeTwo t L :=
    situation.surjectsOnDegreeTwo_of_two_mul_genus_add_one_le L hdeg
  have hgi : g ≫ i = r := htriangle
  letI : IsClosedImmersion (g ≫ i) := hgi.symm ▸ hr
  have hg : IsClosedImmersion g := IsClosedImmersion.of_comp_isClosedImmersion g i
  have hz : IsZeroDimensionalOfDegree (g ≫ t) 2 := by
    change IsZeroDimensionalOfDegree (g ≫ i ≫ s) 2
    rw [← Category.assoc, hgi]
    exact hZ
  rw [← hgi]
  intro y
  let e := (Scheme.Modules.pullbackComp g i).app H
  obtain ⟨a, ha⟩ := sep Z g hg hz (e.inv.val.app (Opposite.op ⊤) y)
  obtain ⟨b, rfl⟩ := hlift a
  exact ⟨b, Scheme.Modules.inv_app_injective e _ ((pullbackSectionTop_comp g i H b).trans ha)⟩

/-- For an integral genus-one curve, degree three suffices in the preceding criterion. -/
theorem recognitionSeparates_of_genusOneSectionCurves
    {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (curves : ∀ (Z : Scheme.{u}) (r : Z ⟶ X), IsClosedImmersion r →
      IsZeroDimensionalOfDegree (r ≫ s) 2 →
      ∃ (C : X.IdealSheafData) (dimC : topologicalKrullDim C.subscheme = 1),
        IsIntegral C.subscheme ∧ genus (C.subschemeι ≫ s) = 1 ∧
        invertibleCurveDegree k (C.subschemeι ≫ s) dimC.le
          ((Scheme.Modules.pullback C.subschemeι).obj H) = 3 ∧
        Function.Surjective (pullbackSectionTop C.subschemeι H) ∧
        ∃ g : Z ⟶ C.subscheme, g ≫ C.subschemeι = r) :
    SurjectsOnDegreeTwo s H := by
  apply recognitionSeparates_of_integralSectionCurves s H
  intro Z r hr hZ
  obtain ⟨C, dimC, hC, hgen, hdeg, hlift, hg⟩ := curves Z r hr hZ
  refine ⟨C, dimC, hC, ?_, hlift, hg⟩
  rw [hgen, hdeg]
  decide

end FanoThreefolds
