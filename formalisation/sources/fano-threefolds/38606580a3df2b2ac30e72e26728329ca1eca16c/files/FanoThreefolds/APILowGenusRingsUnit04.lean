import FanoThreefolds.APILowGenusRingsUnit02
import FanoThreefolds.APILowGenusRingsUnit03
import Mathlib.RingTheory.GradedAlgebra.RingHom

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.GenusOne (gradingK gradingKEquivSections)
open Stacks.GradedSections (sectionRing)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelG.RegularCut

universe u
namespace FanoThreefolds.PanelE.API20261207

attribute [local instance] MvPolynomial.gradedAlgebra
  Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory Stacks.SectionRingGeometric.schemeBraidedCategory
  Stacks.SectionRingGeometric.schemePreadditive Stacks.SectionRingGeometric.schemeTensorRightAdditive
  Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections.sectionAlgebra
  Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections.globalSectionsModule

/-- A projective regular sequence presents the section ring of the supplied
hyperplane polarization whenever the complete intersection has positive dimension. -/
theorem regularCutPresentation {k : Type u} [Field k] {N c : ℕ} {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k N)) [IsClosedImmersion j]
    (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A] (pol : cutTwist j 1 ≅ A)
    (d : Fin c → ℕ) (F : ∀ i, polyGrading k N (d i)) (room : c < N)
    (reg : RingTheory.Sequence.IsRegular (MvPolynomial (Fin (N+1)) k) (List.ofFn fun i => (F i).val))
    (ker : j.ker = ⨆ i, equationIdeal (F i)) :
    letI : X.Over (Spec (.of k)) := ⟨j ≫ projToSpecCoeff k N⟩
    WeightedPresentation (k := k) A (N+1) c (fun _ => 1) d (fun _ _ => True) := by
  classical
  letI : X.Over (Spec (.of k)) := ⟨j ≫ projToSpecCoeff k N⟩
  let t := projectiveCutTower d F j reg ker
  have len : (formList d F).length < N := by simpa only [formList, List.length_ofFn] using room
  obtain ⟨φ,E,ev⟩ := exists_form_algHom j A pol (cutTower_forms_onto t len 0)
  let G := polyGrading k N
  let H := gradingK A k
  have graded {n} (a : G n) : φ a.val ∈ H n := by
    rw [ev n a]
    exact Subtype.prop _
  have zero {n} (a : G n) : φ a.val = 0 ↔ LowGenus.restrictForms j n a = 0 := by
    rw [ev n a]
    constructor
    · intro hz
      have hg := (Subtype.ext hz : (gradingKEquivSections A k n).symm
        ((E n).hom.app ⊤ (LowGenus.restrictForms j n a)) = 0)
      have hs := congrArg (gradingKEquivSections A k n) hg
      rw [LinearEquiv.apply_symm_apply, map_zero] at hs
      exact Scheme.Modules.hom_app_injective (E n) _ (hs.trans (map_zero _).symm)
    · intro hz
      exact congrArg Subtype.val ((gradingKEquivSections A k n).symm.map_eq_zero_iff.mpr
        ((congrArg ((E n).hom.app ⊤) hz).trans (map_zero _)))
  have each {n} (y : H n) : y.val ∈ φ.range := by
    obtain ⟨a, ha⟩ := cutTower_forms_onto t len n ((E n).inv.app ⊤ (gradingKEquivSections A k n y))
    refine ⟨a.val, ?_⟩
    change φ a.val = y.val
    refine (ev n a).trans (congrArg Subtype.val ((gradingKEquivSections A k n).eq_symm_apply.mpr ?_).symm)
    exact ((congrArg ((E n).hom.app ⊤) ha).trans (Scheme.Modules.app_inv_app (E n).symm ⊤ _)).symm
  refine ⟨fun i => (F i).val,φ,fun i => graded (⟨_, MvPolynomial.isHomogeneous_X k i⟩ : G 1),
    ?_, le_antisymm ?_ ?_, reg, ?_, fun _ => trivial⟩
  · intro y
    change y ∈ φ.range
    rw [← DirectSum.sum_support_decompose H y]
    exact φ.range.sum_mem fun n _ => each _
  · let f : GradedRingHom G H := ⟨φ.toRingHom, fun hx => graded ⟨_,hx⟩⟩
    intro x hx
    have fx : f x = 0 := hx
    rw [← DirectSum.sum_support_decompose G x]
    apply Ideal.sum_mem
    intro n _
    have hz : f (DirectSum.decompose G x n) = 0 := by
      rw [f.map_directSumDecompose,fx,DirectSum.decompose_zero] <;> rfl
    have mem := cutTower_form_mem_span t len n _ ((zero _).mp hz)
    simpa only [Set.range,formList,List.map_ofFn,Function.comp_def,List.mem_ofFn] using mem
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (zero (F i)).mpr ((LowGenus.equationIdeal_le_iff j (F i)).mp ((le_iSup _ i).trans ker.ge))
  · intro i a ha
    have hh : (F i).val.IsHomogeneous (d i) := (F i).property
    rw [hh.degree_eq_sum_deg_support ha]
    simp only [mul_one]
    exact (Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => Finsupp.notMem_support_iff.mp hx)).symm

end FanoThreefolds.PanelE.API20261207
