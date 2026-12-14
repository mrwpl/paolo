import FanoThreefolds.PanelBRemainingProposals
import StacksFrontier.AlgebraicGeometry.ProjInvertibleLocus.Locality
import StacksFrontier.AlgebraicGeometry.TwistTensor.Basic
import StacksFrontier.AlgebraicGeometry.ProjNoetherian.AmpleDegree
import StacksFrontier.AlgebraicGeometry.AmplePositivePower.Basic
import Mathlib.Algebra.MvPolynomial.Division

open AlgebraicGeometry CategoryTheory MonoidalCategory MvPolynomial
open Stacks.RingTheory.HomogeneousQuotient Stacks.AlgebraicGeometry

universe u
namespace FanoThreefolds.PanelB.DegreeOne.SexticEquation
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra

variable {k : Type u} [Field k] (F : SexticEquation k)

abbrev coordinate (i : Fin 5) : F.coordinateRing := Ideal.Quotient.mk F.ideal.toIdeal (X i)

lemma coordinate_mem (i : Fin 5) : F.coordinate i ∈ F.grading (sexticWeights i) :=
  quotientGrading_mk_mem _ F.ideal (isWeightedHomogeneous_X k sexticWeights i)

set_option maxHeartbeats 800000 in
/-- Every relevant homogeneous prime misses a variable. -/
lemma exists_coordinate_notMem (x : F.model) : ∃ i, F.coordinate i ∉ x.asHomogeneousIdeal := by
  classical
  by_contra! hall
  apply x.not_irrelevant_le
  apply (HomogeneousIdeal.irrelevant_le F.grading).2
  intro n hn p hp
  change p ∈ F.grading n at hp
  obtain ⟨P, hP, rfl⟩ := (mem_quotientGrading_iff _ F.ideal).1 hp
  change P.IsWeightedHomogeneous sexticWeights n at hP
  change Ideal.Quotient.mk _ P ∈ x.asHomogeneousIdeal.toIdeal
  rw [P.as_sum, map_sum]
  apply Ideal.sum_mem
  intro d hd
  have hdeg := hP (MvPolynomial.mem_support_iff.mp hd)
  obtain ⟨j, hj⟩ : ∃ j, d j ≠ 0 := by
    by_contra! he
    have : d = 0 := Finsupp.ext he
    simp [this] at hdeg
    omega
  obtain ⟨a, ha⟩ := (MvPolynomial.X_dvd_monomial (i := j) (j := d) (r := P.coeff d)).2 (Or.inr hj)
  rw [ha, map_mul]
  exact Ideal.mul_mem_right _ _ (hall j)

/-- Restriction to one of the two axes leaves just its pure power. -/
private lemma coordinate_mem_of_other_mem (x : F.model) (i : Fin 5) (m : ℕ)
    (hm : m * sexticWeights i = 6) (hpos : 0 < sexticWeights i)
    (hc : F.polynomial.coeff (Finsupp.single i m) ≠ 0)
    (ho : ∀ j, j ≠ i → F.coordinate j ∈ x.asHomogeneousIdeal) : F.coordinate i ∈ x.asHomogeneousIdeal := by
  classical
  let P := x.asHomogeneousIdeal.toIdeal
  let φ := (Ideal.Quotient.mk P).comp (Ideal.Quotient.mk F.ideal.toIdeal)
  let d₀ := Finsupp.single i m
  have hz : φ F.polynomial = 0 := by
    change Ideal.Quotient.mk P (Ideal.Quotient.mk _ F.polynomial) = 0
    have hF : Ideal.Quotient.mk F.ideal.toIdeal F.polynomial = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    rw [hF, map_zero]
  conv_lhs at hz => rw [F.polynomial.as_sum, map_sum]
  rw [Finset.sum_eq_single_of_mem d₀ (MvPolynomial.mem_support_iff.mpr hc)] at hz
  · rw [monomial_eq, Finsupp.prod_single_index (by simp), map_mul, map_pow] at hz
    letI : P.IsPrime := x.isPrime
    have hunit := (isUnit_iff_ne_zero.mpr hc).map (φ.comp MvPolynomial.C)
    have hp : (φ (X i)) ^ m = 0 := hunit.mul_right_eq_zero.mp hz
    exact Ideal.Quotient.eq_zero_iff_mem.mp (pow_eq_zero_iff'.mp hp).1
  · intro d hd hne
    obtain ⟨j, hji, hj⟩ : ∃ j, j ≠ i ∧ d j ≠ 0 := by
      by_contra! h
      have he : d = Finsupp.single i (d i) := by
        ext j
        by_cases hji : j = i <;> simp [hji, h]
      have hdg := F.homogeneous (MvPolynomial.mem_support_iff.mp hd)
      rw [he, Finsupp.weight_single] at hdg
      have : d i = m := Nat.eq_of_mul_eq_mul_right hpos (hdg.trans hm.symm)
      exact hne (he.trans (congrArg (Finsupp.single i) this))
    obtain ⟨a, ha⟩ := (MvPolynomial.X_dvd_monomial (i := j) (j := d) (r := F.polynomial.coeff d)).2 (Or.inr hj)
    rw [ha, map_mul, show φ (X j) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (ho j hji), zero_mul]

lemma ratioLocus_one (h : SexticAdmissible F) : ProjShared.ratioLocus F.grading 1 = ⊤ := by
  classical
  apply top_le_iff.mp
  intro x _
  apply (ProjShared.mem_ratioLocus_iff F.grading 1 x).2
  by_cases H : ∃ j, sexticWeights j = 1 ∧ F.coordinate j ∉ x.asHomogeneousIdeal
  · obtain ⟨j, hj, hx⟩ := H
    exact ⟨0, F.coordinate j, 1, by simpa only [zero_add, ← hj] using F.coordinate_mem j,
      SetLike.one_mem_graded _, hx,
      fun h1 => x.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)⟩
  push_neg at H
  have others (j : Fin 5) (h3 : j ≠ 3) (h4 : j ≠ 4) : F.coordinate j ∈ x.asHomogeneousIdeal := by
    apply H
    fin_cases j <;> first | rfl | contradiction
  have both : ¬ (F.coordinate 3 ∈ x.asHomogeneousIdeal ∧ F.coordinate 4 ∈ x.asHomogeneousIdeal) := by
    rintro ⟨h3, h4⟩
    obtain ⟨j, hj⟩ := F.exists_coordinate_notMem x
    by_cases h : j = 3
    · exact hj (h ▸ h3)
    by_cases h' : j = 4
    · exact hj (h' ▸ h4)
    exact hj (others j h h')
  refine ⟨2, F.coordinate 4, F.coordinate 3, F.coordinate_mem 4, F.coordinate_mem 3, ?_, ?_⟩
  · intro h4
    exact both ⟨F.coordinate_mem_of_other_mem x 3 3 rfl (by decide) h.1 (fun j hj => by
      by_cases he : j = 4
      · exact he ▸ h4
      exact others j hj he), h4⟩
  · intro h3
    exact both ⟨h3, F.coordinate_mem_of_other_mem x 4 2 rfl (by decide) h.2.1 (fun j hj => by
      by_cases he : j = 3
      · exact he ▸ h3
      exact others j he hj)⟩

lemma invertible_twist (h : SexticAdmissible F) (n : ℤ) :
    Stacks.Ample.IsInvertibleModule F.model (F.twist n) := by
  have e := ProjInvertibleLocus.isInvertible_twistingSheaf_of_ratioLocus_eq_top F.grading
    (F.ratioLocus_one h) n
  simpa only [Nat.cast_one, one_mul] using e

/-- The quadrics have no common zero. A prime containing all three weight-one
coordinates and the weight-two coordinate would have to contain the weight-three one. -/
lemma degreeOpen_two (h : SexticAdmissible F) : Proj.degreeOpen F.grading 2 = ⊤ := by
  classical
  refine top_le_iff.mp fun x _ => ?_
  obtain ⟨j, hj, hx⟩ : ∃ j, j ≠ 4 ∧ F.coordinate j ∉ x.asHomogeneousIdeal := by
    by_contra! hn
    have h4 := F.coordinate_mem_of_other_mem x 4 2 rfl (by decide) h.2.1 hn
    obtain ⟨j, hj⟩ := F.exists_coordinate_notMem x
    by_cases hj4 : j = 4
    · exact hj (hj4 ▸ h4)
    exact hj (hn j hj4)
  have hdiv : sexticWeights j ∣ 2 := by fin_cases j <;> first | decide | contradiction
  exact Proj.degreeOpen_le_of_dvd F.grading hdiv (by decide)
    (Proj.basicOpen_le_degreeOpen F.grading (F.coordinate_mem j) hx)

@[instance_reducible] local instance twistMonoidal (X : Scheme.{u}) : MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

def twistProduct (h : SexticAdmissible F) (a b : ℤ) :
    F.twist a ⊗ F.twist b ≅ F.twist (a + b) := by
  let P (i j : ℤ) := IsIso (ProjInvertibleLocus.twistMultiplicationMap F.grading i j)
  have e : P ((1 : ℤ) * a) ((1 : ℤ) * b) :=
    TwistTensor.isIso_twistMultiplicationMap_of_ratioLocus_eq_top F.grading
      (F.ratioLocus_one h) a b
  exact @asIso _ _ _ _ (ProjInvertibleLocus.twistMultiplicationMap F.grading a b)
    ((congrArg₂ P (one_mul a) (one_mul b)).mp e)

theorem ample_twist_two (h : SexticAdmissible F) :
    letI := F.invertible_twist h 2
    Scheme.Modules.IsAmple F.model (F.twist 2) :=
  ProjAmpleDegree.isAmple_twistingSheaf F.grading (by decide : 0 < 2) (F.degreeOpen_two h)

theorem ample_twist_one (h : SexticAdmissible F) :
    letI := F.invertible_twist h 1
    Scheme.Modules.IsAmple F.model (F.twist 1) := by
  let X := F.model
  let H := F.twist 1
  letI := F.invertible_twist h 1
  letI := F.invertible_twist h 2
  let P := Stacks.Ample.tensorPowModule X H
  letI := Stacks.Ample.isInvertibleModule_tensorPowModule X H 2
  let e : P 2 ≅ F.twist 2 := (Stacks.Ample.tensorPowModuleAddIso X H 1 1).symm ≪≫
    whiskerRightIso (Stacks.Ample.tensorPowModuleOneIso X H) (P 1) ≪≫
    whiskerLeftIso H (Stacks.Ample.tensorPowModuleOneIso X H) ≪≫ F.twistProduct h 1 1
  apply (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X H).2
  apply (Stacks.AmplePositivePower.isAmple_iff_isAmple_tensorPowModule H 2 (by decide)).2
  exact (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X (P 2)).1
    (Scheme.Modules.isAmple_of_iso e.symm (F.ample_twist_two h))

end
end FanoThreefolds.PanelB.DegreeOne.SexticEquation
