import FanoThreefolds.APILowGenusRingsUnit07

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.GradedSections (sectionRing)
open Stacks.TensorPowers (natTensorPow)
open AlgebraicGeometry.GenusOne (gradingK)
open FanoThreefolds.PanelG.RegularCut

universe u
namespace FanoThreefolds.PanelE.API20261207
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible cutBaseInvertible cutTwistInvertible
  Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
  Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory Stacks.SectionRingGeometric.schemeBraidedCategory
  Stacks.SectionRingGeometric.schemePreadditive Stacks.SectionRingGeometric.schemeTensorRightAdditive
  Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections.sectionAlgebra
  Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections.globalSectionsModule

private theorem rangeRank_of_same_kernel {k V M P : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup M] [Module k M] [AddCommGroup P] [Module k P] [Module.Finite k V]
    (f : V →ₗ[k] M) (g : V →ₗ[k] P) (same : ∀ x, f x = 0 ↔ g x = 0) (onto : Function.Surjective g) :
    Module.finrank k (LinearMap.range f) = Module.finrank k P := by
  have h : LinearMap.ker f = LinearMap.ker g := Submodule.ext same
  have hf := f.finrank_range_add_finrank_ker
  have hg := g.finrank_range_add_finrank_ker
  rw [h] at hf
  rw [LinearMap.range_eq_top.mpr onto,finrank_top] at hg
  omega

set_option maxHeartbeats 650000 in
/-- Graded coordinates for a flat double cover of a regular projective base, derived from
its twisted projection-formula ranks and descent of homogeneous quotients. -/
theorem doubleCoverCoordinates {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {N w : ℕ}
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (π : X ⟶ Y) [Flat π] (onto : Function.Surjective π)
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k N)) [IsProper (j ≫ projToSpecCoeff k N)]
    (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k N)) (tri : π ≫ i = j) (image : j.ker = i.ker)
    {ls : List (Form k N)} (tower : CutTower k N i ls) (room : ls.length < N)
    (baseIdeal : i.ker = formsIdeal ls)
    (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A] (pol : cutTwist j 1 ≅ A) (hw : 0 < w)
    (dims : ∀ n : ℕ, Module.finrank k (globalSectionsOverField k (j ≫ projToSpecCoeff k N) (cutTwist j n)) =
      Module.finrank k (globalSectionsOverField k (i ≫ projToSpecCoeff k N) (cutTwist i n)) +
      Module.finrank k (globalSectionsOverField k (i ≫ projToSpecCoeff k N) (cutTwist i ((n:ℤ)-w)))) :
    letI : X.Over (Spec (.of k)) := ⟨j ≫ projToSpecCoeff k N⟩
    ∃ (φ : MvPolynomial (Fin (N+1)) k →ₐ[k] sectionRing A) (z : gradingK A k w) (F : polyGrading k N (w+w)),
      (∀ x : Fin (N+1), φ (MvPolynomial.X x) ∈ gradingK A k 1) ∧
      RingHom.ker φ.toRingHom = Ideal.span {x | x ∈ ls.map (fun f => f.2.val)} ∧
      z.val ^ 2 = φ F.val ∧ (∀ a b, z.val * φ b = φ a → φ b = 0) ∧
      ∀ n (t : gradingK A k n), ∃ a b, t.val = φ a + z.val * φ b := by
  classical
  let p := projToSpecCoeff k N
  let s := j ≫ p
  let q := i ≫ p
  letI : X.Over (Spec (.of k)) := ⟨s⟩
  letI : IsClosedImmersion i := tower.closedImmersion
  let G := polyGrading k N
  let H := gradingK A k
  letI (n : ℕ) : Module.Finite k (G n) := Module.Finite.of_fg (MvPolynomial.homogeneousSubmodule_fg _ _ _)
  let rankBase (n : ℤ) := Module.finrank k (globalSectionsOverField k q (cutTwist i n))
  have negative {n : ℤ} (neg : n < 0) : rankBase n = 0 := by
    have van : IsZero (cohomologyOverField k q (cutTwist i n) 0) :=
      (ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of k)).inv ≫ q.appLE ⊤ ⊤ (by simp)).hom).map_isZero
        (GenusFive.towerVanish tower n 0 (by omega) (fun _ => neg))
    letI := ModuleCat.subsingleton_of_isZero van
    exact (finrank_globalSectionsOverField k q _).trans Module.finrank_zero_of_subsingleton
  have baseZero : rankBase 0 = 1 := (finrank_globalSectionsOverField k q _).trans
    ((finrank_cohomologyOverField_eq_of_iso k q (cutTwistUnit i) 0).trans (recognitionConstantRank q))
  have eqK {n} (a : G n) : LowGenus.restrictForms j n a = 0 ↔ LowGenus.restrictForms i n a = 0 := by
    rw [← LowGenus.equationIdeal_le_iff, ← LowGenus.equationIdeal_le_iff, image]
  have baseRank (n : ℕ) := rangeRank_of_same_kernel (LowGenus.restrictForms j n) (LowGenus.restrictForms i n)
    eqK (cutTower_forms_onto tower room n)
  have low (n : ℕ) (hn : n < w) : Module.finrank k (globalSectionsOverField k s (cutTwist j n)) = rankBase n := by
    have h := dims n
    change _ = rankBase n + rankBase ((n:ℤ)-w) at h
    rwa [negative (n := (n : ℤ) - w) (by omega),add_zero] at h
  letI : (cutTwist j (0:ℤ)).IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k s _
  letI := recognitionSectionsFinite s (cutTwist j (0:ℤ))
  have ontoZero : Function.Surjective (LowGenus.restrictForms j 0) := LinearMap.range_eq_top.mp
    (Submodule.eq_top_of_finrank_eq ((baseRank 0).trans (low 0 hw).symm))
  obtain ⟨φ,E,he⟩ := exists_form_algHom j A pol ontoZero
  have ev : EvaluatesForms A j φ E := he
  have hr (n : ℕ) : Module.finrank k (LinearMap.range (formToGrade ev n)) = rankBase n :=
    rangeRank_of_same_kernel _ (LowGenus.restrictForms i n) (fun a => by
      rw [← Subtype.coe_inj]; exact (evalForm_zero_iff ev a).trans (eqK a)) (cutTower_forms_onto tower room n)
  have rankH (n : ℕ) : Module.finrank k (H n) = Module.finrank k (globalSectionsOverField k s (cutTwist j n)) :=
    (GenusOne.finrank_gradingK A k n).trans ((finrank_cohomologyOverField_eq_of_iso k s (E n).symm 0).trans
      (finrank_globalSectionsOverField k s _).symm)
  have finite (n : ℕ) : Module.Finite k (H n) := by
    letI := Stacks.SectionProduct.isInvertibleModule_natTensorPow A n
    letI : (natTensorPow A n).IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k s _
    letI : FiniteDimensional k (cohomologyOverField k (X ↘ Spec (.of k)) (natTensorPow A n) 0) :=
      finiteDimensional_cohomologyOverField_of_isProper k s (natTensorPow A n) 0
    exact GenusOne.finiteDimensional_gradingK A k n
  obtain ⟨z,F,sq,ind,span⟩ := quadratic_section_generator ev finite
    (fun n hn => (hr n).trans ((low n hn).symm.trans (rankH n).symm))
    (fun m => by
      rw [rankH,hr,hr]
      have h := dims (w + m)
      rw [show ((w+m : ℕ):ℤ)-w = m by omega] at h
      exact h)
    (by rw [hr]; change 0 < rankBase 0; rw [baseZero]; decide)
    (fun y a b => descend_quotient_of_forms ev π onto i tower room tri image y a b)
  refine ⟨φ,z,F,fun x => (formToGrade ev 1 ⟨_,MvPolynomial.isHomogeneous_X k x⟩).2,?_,sq,ind,span⟩
  apply le_antisymm
  · let f : GradedRingHom G H := ⟨φ.toRingHom,fun hx => (formToGrade ev _ ⟨_,hx⟩).2⟩
    intro a ha
    have fa : f a = 0 := ha
    rw [← DirectSum.sum_support_decompose G a]
    apply Ideal.sum_mem
    intro n _
    have hz : f (DirectSum.decompose G a n) = 0 := by
      rw [f.map_directSumDecompose, fa, DirectSum.decompose_zero] <;> rfl
    exact cutTower_form_mem_span tower room n _ ((eqK _).mp ((evalForm_zero_iff ev _).mp hz))
  · apply Ideal.span_le.mpr
    intro x hx
    obtain ⟨a,mem,rfl⟩ := List.mem_map.mp hx
    apply (evalForm_zero_iff ev _).mpr
    apply (eqK _).mpr
    apply (LowGenus.equationIdeal_le_iff _ _).mp
    rw [baseIdeal]
    exact le_iSup_of_le a (le_iSup_of_le mem le_rfl)

end
end FanoThreefolds.PanelE.API20261207

