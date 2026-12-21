import FanoThreefolds.APILowGenusRingsUnit02
import FanoThreefolds.APILowGenusRingsUnit05

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.GradedSections (sectionRing mulMap)
open Stacks.TensorPowers (natTensorPow)
open AlgebraicGeometry.GenusOne (gradingK gradingKEquivSections)
open Stacks.AlgebraicGeometry.ProjChartFromRatios (secOf mulSections)
open FanoThreefolds.PanelG.RegularCut
open FanoThreefolds.DegreeOneResume.NativeGradedRestriction

universe u
namespace FanoThreefolds.PanelE.API20261207
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible cutBaseInvertible cutTwistInvertible
  Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory Stacks.SectionRingGeometric.schemeBraidedCategory
  Stacks.SectionRingGeometric.schemePreadditive Stacks.SectionRingGeometric.schemeTensorRightAdditive
  Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections.sectionAlgebra
  Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections.globalSectionsModule

variable {k : Type u} [Field k] {N : ℕ} {X Y : Scheme.{u}} [X.Over (Spec (.of k))]
  (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
  (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k N))
  (φ : MvPolynomial (Fin (N+1)) k →ₐ[k] sectionRing A)
  (E : ∀ n : ℕ, cutTwist j (n : ℤ) ≅ natTensorPow A n)

/-- Comparison of a polynomial homomorphism with the pullback of every homogeneous form. -/
def EvaluatesForms : Prop := ∀ n (a : polyGrading k N n),
  φ a.val = ((gradingKEquivSections A k n).symm ((E n).hom.app ⊤ (LowGenus.restrictForms j n a))).val

variable {A j φ E} (ev : EvaluatesForms A j φ E)

def formToGrade (n : ℕ) : polyGrading k N n →ₗ[k] gradingK A k n :=
  (φ.toLinearMap.comp (polyGrading k N n).subtype).codRestrict _ (fun a => by
    change φ a.val ∈ gradingK A k n
    rw [ev n a]
    exact Subtype.prop _)

private theorem section_formToGrade {n : ℕ} (a : polyGrading k N n) :
    gradingKEquivSections A k n (formToGrade ev n a) = (E n).hom.app ⊤ (LowGenus.restrictForms j n a) := by
  rw [show formToGrade ev n a = _ from Subtype.ext (ev n a), LinearEquiv.apply_symm_apply]

include ev

theorem evalForm_zero_iff {n : ℕ} (a : polyGrading k N n) :
    φ a.val = 0 ↔ LowGenus.restrictForms j n a = 0 := by
  change (formToGrade ev n a).val = (0 : gradingK A k n).val ↔ _
  rw [← Subtype.ext_iff, ← (gradingKEquivSections A k n).map_eq_zero_iff, section_formToGrade]
  exact ⟨fun h => Scheme.Modules.hom_app_injective (E n) _ (h.trans (map_zero _).symm),
    fun h => (congrArg ((E n).hom.app ⊤) h).trans (map_zero _)⟩

/-- On a finite flat double model a degree-w section which becomes a quotient of base
forms already descends to a degree-w base form. -/
theorem descend_quotient_of_forms [IsIntegral X] [IsIntegral Y] (π : X ⟶ Y) [Flat π]
    (onto : Function.Surjective π) (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k N))
    {ls : List (Form k N)} (tower : CutTower k N i ls) (room : ls.length < N)
    (factor : π ≫ i = j) (image : j.ker = i.ker) {w m : ℕ} (y : gradingK A k w)
    (a : polyGrading k N (w+m)) (b : polyGrading k N m) (bn : φ b.val ≠ 0)
    (eq : y.val * φ b.val = φ a.val) : ∃ c : polyGrading k N w, y.val = φ c.val := by
  let gy := gradingKEquivSections A k w y
  let ar := (E m).hom ≫ mulMap (secOf A gy) m ≫ (E (w+m)).inv
  have prod : (⟨y.val * (formToGrade ev m b).val, SetLike.mul_mem_graded y.2 (formToGrade ev m b).2⟩ :
      gradingK A k (w+m)) = formToGrade ev (w+m) a := Subtype.ext eq
  have se := sections_of_product A y (formToGrade ev m b)
  rw [prod, section_formToGrade, section_formToGrade] at se
  have action : ar.app ⊤ (LowGenus.restrictForms j m b) = LowGenus.restrictForms j (w+m) a :=
    (congrArg ((E (w+m)).inv.app ⊤) se.symm).trans (Scheme.Modules.app_inv_app _ _ _)
  have mapped : (equationIdeal a).comap j ≤ (equationIdeal b).comap j := by
    rw [← cutIdeal_eq_comap j (⟨w+m,a⟩ : Form k N), ← cutIdeal_eq_comap j (⟨m,b⟩ : Form k N)]
    unfold cutIdeal
    rw [cutSection_eval,cutSection_eval]
    exact Scheme.IdealSheafData.ofIdeals_mono (fun U => Ideal.span_mono (zeroScheme_generators_subset ar action U.1))
  have ker_equiv {n} (f : polyGrading k N n) : φ f.val = 0 ↔ LowGenus.restrictForms i n f = 0 := by
    rw [evalForm_zero_iff ev, ← LowGenus.equationIdeal_le_iff, ← LowGenus.equationIdeal_le_iff, image]
  obtain ⟨c,hc⟩ := cover_form_division π onto i tower room a b (fun z => bn ((ker_equiv b).2 z)) (by rwa [factor])
  let cb : polyGrading k N (w+m) := ⟨c.val*b.val,SetLike.mul_mem_graded c.2 b.2⟩
  have diff := (ker_equiv (a-cb)).2 (by rw [map_sub]; exact sub_eq_zero.mpr hc)
  have diff' : φ a.val - φ c.val * φ b.val = 0 := by simpa only [cb, Submodule.coe_sub, map_sub, map_mul] using diff
  refine ⟨c,?_⟩
  by_contra ne
  have nz := grade_mul_ne_zero (k := k) A (y-formToGrade ev w c) (formToGrade ev m b)
    (fun h => ne (congrArg Subtype.val (sub_eq_zero.mp h))) (fun h => bn (congrArg Subtype.val h))
  apply nz
  change (y.val - φ c.val) * φ b.val = 0
  rw [sub_mul,eq,diff']

end
end FanoThreefolds.PanelE.API20261207

