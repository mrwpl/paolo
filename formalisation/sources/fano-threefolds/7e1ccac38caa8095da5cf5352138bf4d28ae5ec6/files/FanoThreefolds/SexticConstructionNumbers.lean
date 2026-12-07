import FanoThreefolds.SexticConstructionGeometry
import FanoThreefolds.QuadricsNumericsPolynomial
import StacksFrontier.AlgebraicGeometry.ProjLargeDegrees.Main
import StacksFrontier.AlgebraicGeometry.ProjLargeDegreeSections.KernelData
import StacksFrontier.AlgebraicGeometry.Intersection.Projections.UniversalFamilyOverProjectiveSpace
import StacksFrontier.RingTheory.HilbertFunction.Numerical
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.IdealSheafOfHypersurface
import StacksFrontier.AlgebraicGeometry.Curves.PlaneCurveGenus
import StacksFrontier.RingTheory.MvPolynomial.WeightedGradedPieces

open MvPolynomial Stacks.RingTheory.HomogeneousQuotient

universe u
namespace FanoThreefolds.PanelB.DegreeOne.SexticEquation
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra

private abbrev Ambient (k : Type u) [Field k] (n : ℕ) := weightedHomogeneousSubmodule k sexticWeights n
private abbrev Exponents (n : ℕ) := {a : Fin 5 →₀ ℕ // Finsupp.weight sexticWeights a = n}

private instance finiteExponents (n : ℕ) : Finite (Exponents n) :=
  (Finsupp.finite_of_nat_weight_eq sexticWeights (by decide) n).to_subtype

private theorem ambientRank (k : Type u) [Field k] (n : ℕ) :
    Module.finrank k (Ambient k n) = Nat.card (Exponents n) := by
  letI := Fintype.ofFinite (Exponents n)
  let e : Ambient k n ≃ₗ[k] (Exponents n →₀ k) := weightedHomogeneousSubmoduleEquivFinsupp k sexticWeights n
  rw [e.finrank_eq, Module.finrank_finsupp_self, Nat.card_eq_fintype_card]

set_option maxHeartbeats 700000 in
/-- Multiplication by the literal equation gives the six-degree shift in the Hilbert function. -/
theorem quotientRank (k : Type u) [Field k] (F : SexticEquation k) (h : SexticAdmissible F) (n : ℕ) :
    Module.finrank k (F.grading (n + 6)) + Module.finrank k (Ambient k n) =
      Module.finrank k (Ambient k (n+6)) := by
  let S := MvPolynomial (Fin 5) k
  let m : Ambient k n →ₗ[k] Ambient k (n+6) :=
    ((LinearMap.mulRight k F.polynomial).comp (Ambient k n).subtype).codRestrict _
      (fun p => SetLike.mul_mem_graded p.2 F.homogeneous)
  let q : Ambient k (n+6) →ₗ[k] F.grading (n+6) :=
    (((F.ideal.toIdeal.restrictScalars k).mkQ).comp (Ambient k (n+6)).subtype).codRestrict _
      (fun p => quotientGrading_mk_mem _ F.ideal p.2)
  have hF : F.polynomial ≠ 0 := fun e => h.1 (by simp [e])
  have inj : Function.Injective m := fun _ _ e => Subtype.ext (mul_right_cancel₀ hF (congrArg Subtype.val e))
  have onto : Function.Surjective q := by
    rintro ⟨a,ha⟩
    obtain ⟨p,hp,rfl⟩ := (mem_quotientGrading_iff _ F.ideal).1 ha
    exact ⟨⟨p,hp⟩,rfl⟩
  have ker : LinearMap.ker q = LinearMap.range m := by
    ext p
    constructor
    · intro hp
      have hx : (p : S) ∈ Ideal.span {F.polynomial} := Ideal.Quotient.eq_zero_iff_mem.mp
        (congrArg Subtype.val (LinearMap.mem_ker.mp hp))
      obtain ⟨a,ha,he⟩ := Stacks.GradedRing.exists_mem_mul_eq_of_mem_span_singleton
        (weightedHomogeneousSubmodule k sexticWeights) F.homogeneous p.2 hx
      exact ⟨⟨a,ha⟩, Subtype.ext ((mul_comm _ _).trans he.symm)⟩
    · rintro ⟨a,rfl⟩
      apply LinearMap.mem_ker.mpr
      apply Subtype.ext
      change Ideal.Quotient.mk F.ideal.toIdeal ((a : S) * F.polynomial) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self F.polynomial))
  letI : Module.Finite k (Ambient k (n+6)) := Module.Finite.iff_fg.mpr
    (weightedHomogeneousSubmodule_fg k sexticWeights (by decide) (n+6))
  have hr := q.finrank_range_add_finrank_ker
  rwa [ker, LinearMap.finrank_range_of_inj inj, LinearMap.range_eq_top.mpr onto, finrank_top] at hr

private abbrev Ordinary (r n : ℕ) := {a : Fin r →₀ ℕ // a.degree = n}
private abbrev Normal (n : ℕ) := {a : Exponents n // ¬ 2 ≤ a.val 4}

private theorem weightFormula (v : Fin 5 →₀ ℕ) : Finsupp.weight sexticWeights v =
    v 0 + v 1 + v 2 + 2 * v 3 + 3 * v 4 := by
  rw [Finsupp.weight_eq_sum]
  simp [Fin.sum_univ_succ, sexticWeights, Nat.mul_comm, Nat.add_assoc]

private abbrev vec {r : ℕ} (v : Fin r → ℕ) := Finsupp.equivFunOnFinite.symm v

private def removeTwo (n : ℕ) : {a : Exponents (n+6) // 2 ≤ a.val 4} ≃ Exponents n where
  toFun := fun ⟨⟨a,ha⟩,h⟩ => ⟨vec ![a 0,a 1,a 2,a 3,a 4 - 2], by
    rw [weightFormula] at ha ⊢
    change 2 ≤ a 4 at h
    simp [vec]; omega⟩
  invFun := fun ⟨a,ha⟩ => ⟨⟨vec ![a 0,a 1,a 2,a 3,a 4 + 2], by
    rw [weightFormula] at ha ⊢; simp [vec]; omega⟩, by simp [vec]⟩
  left_inv := by
    rintro ⟨⟨a,ha⟩,h⟩
    change 2 ≤ a 4 at h
    apply Subtype.ext; apply Subtype.ext; ext i; fin_cases i <;> simp [vec] <;> omega
  right_inv := by rintro ⟨a,ha⟩; apply Subtype.ext; ext i; fin_cases i <;> simp [vec]

private theorem degreeFour (a : Fin 4 →₀ ℕ) : a.degree = a 0 + a 1 + a 2 + a 3 := by
  simp [Finsupp.degree_eq_sum, Fin.sum_univ_succ, add_assoc]
private theorem degreeThree (a : Fin 3 →₀ ℕ) : a.degree = a 0 + a 1 + a 2 := by
  simp [Finsupp.degree_eq_sum, Fin.sum_univ_succ, add_assoc]

/-- The semigroup generated by two and three contains every nonnegative integer except one.
Its representative with exponent of the weight-three variable below two is unique. -/
private def normalEquiv (n : ℕ) : Normal n ≃ {a : Ordinary 4 n // ¬ a.val 3 = 1} where
  toFun := fun ⟨⟨a,ha⟩,h⟩ => ⟨⟨vec ![a 0,a 1,a 2,2*a 3+3*a 4], by
    rw [weightFormula] at ha; rw [degreeFour]; simp [vec]; omega⟩, by simp [vec]; omega⟩
  invFun := fun ⟨⟨a,ha⟩,h⟩ => ⟨⟨vec ![a 0,a 1,a 2,(a 3 - 3*(a 3 % 2))/2,a 3 % 2], by
    change a 3 ≠ 1 at h
    rw [degreeFour] at ha; rw [weightFormula]; simp [vec]; omega⟩, by simp [vec]; omega⟩
  left_inv := by
    rintro ⟨⟨a,ha⟩,h⟩; change ¬ 2 ≤ a 4 at h
    apply Subtype.ext; apply Subtype.ext; ext i; fin_cases i <;> simp [vec] <;> omega
  right_inv := by
    rintro ⟨⟨a,ha⟩,h⟩; change a 3 ≠ 1 at h
    apply Subtype.ext; apply Subtype.ext; ext i; fin_cases i <;> simp [vec] <;> omega

private def omitOne (n : ℕ) : {a : Ordinary 4 (n+1) // a.val 3 = 1} ≃ Ordinary 3 n where
  toFun := fun ⟨⟨a,ha⟩,h⟩ => ⟨vec ![a 0,a 1,a 2], by
    change a 3 = 1 at h; rw [degreeFour] at ha; rw [degreeThree]; simp [vec]; omega⟩
  invFun := fun ⟨a,ha⟩ => ⟨⟨vec ![a 0,a 1,a 2,1], by
    rw [degreeThree] at ha; rw [degreeFour]; simp [vec]; omega⟩, by simp [vec]⟩
  left_inv := by
    rintro ⟨⟨a,ha⟩,h⟩; change a 3 = 1 at h
    apply Subtype.ext; apply Subtype.ext; ext i; fin_cases i <;> simp [vec,h]
  right_inv := by rintro ⟨a,ha⟩; apply Subtype.ext; ext i; fin_cases i <;> simp [vec]

private instance finiteOrdinary (r n : ℕ) : Finite (Ordinary r n) :=
  (Finsupp.finite_of_degree_le (σ := Fin r) n).subset (fun _ h => le_of_eq h) |>.to_subtype

theorem hilbertFunction (k : Type u) [Field k] (F : SexticEquation k) (h : SexticAdmissible F) (n : ℕ) :
    Module.finrank k (F.grading (n+6)) + (n+7).choose 2 = (n+9).choose 3 := by
  classical
  have hw := Nat.card_congr ((Equiv.sumCompl (fun a : Exponents (n+6) => 2 ≤ a.val 4)).symm.trans
    ((removeTwo n).sumCongr (normalEquiv (n+6))))
  have ho := Nat.card_congr ((Equiv.sumCompl (fun a : Ordinary 4 (n+6) => a.val 3 = 1)).symm.trans
    ((omitOne (n+5)).sumCongr (Equiv.refl _)))
  rw [Nat.card_sum] at hw ho
  have hdim := quotientRank k F h n
  rw [ambientRank, ambientRank] at hdim
  have h4 := MvPolynomial.nat_card_degree_eq (Fin 4) (n+6)
  have h3 := MvPolynomial.nat_card_degree_eq (Fin 3) (n+5)
  simp only [Fintype.card_fin] at h3 h4
  rw [show 4 + (n+6) - 1 = (n+6)+3 by omega, Nat.choose_symm_add] at h4
  rw [show 3 + (n+5) - 1 = (n+5)+2 by omega, Nat.choose_symm_add] at h3
  change Nat.card (Ordinary 4 (n+6)) = (n+9).choose 3 at h4
  change Nat.card (Ordinary 3 (n+5)) = (n+7).choose 2 at h3
  omega

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open Stacks.AlgebraicGeometry.ProjStalkGlobalSections
open Stacks.AlgebraicGeometry
open Stacks.Ample (tensorPowModule)
open Filter

@[instance_reducible] local instance numbersMonoidal (X : Scheme.{u}) : MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

variable {k : Type u} [Field k]

section GradedSections

variable {S : Type u} [CommRing S] [Algebra k S] (D : ℕ → Submodule k S) [GradedAlgebra D]

private abbrev coeffMap := Proj.toSpecZero D ≫ Spec.map (CommRingCat.ofHom (algebraMap k (D 0)))

private theorem scalarSection (c : k) :
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (coeffMap D).appTop) c =
      degreeZeroRingToGlobalSections D (algebraMap k (D 0) c) := by
  let z := algebraMap k (D 0) c
  have e : (Scheme.ΓSpecIso (.of k)).inv ≫ (coeffMap D).appTop =
      CommRingCat.ofHom (algebraMap k (D 0)) ≫
      (Scheme.ΓSpecIso (.of (D 0))).inv ≫ (Proj.toSpecZero D).appTop := by
    rw [Scheme.ΓSpecIso_inv_naturality_assoc, coeffMap]
    simp only [Scheme.Hom.appTop, Scheme.Hom.comp_app, Scheme.Hom.preimage_top]
  rw [e]
  refine Subtype.ext (funext fun ⟨x,hx⟩ => HomogeneousLocalization.val_injective _ ?_)
  refine (Stacks.AlgebraicGeometry.ProjEulerSequence.toSpecZero_appTop_val D z x).trans ?_
  symm
  change HomogeneousLocalization.val ((degreeZeroRingToGlobalSections D z).val ⟨x,hx⟩) = _
  rw [← Proj.stalkIso'_germ D ⊤ x hx (degreeZeroRingToGlobalSections D z),
    degreeZeroRingToGlobalSections_stalk, ← Localization.mk_one_eq_algebraMap]
  rfl

private def sectionLinear (n : ℕ) :
    D n →ₗ[k] globalSectionsOverField k (coeffMap D) (twistingSheaf D n) where
  toFun := degreeSection D n
  map_add' := map_add (degreeSectionHom D n)
  map_smul' c a := by
    refine (Stacks.AlgebraicGeometry.ProjectiveSpaceSections.degreeSection_smul_of_coe_eq_mul
      D n (algebraMap k (D 0) c) a (c • a) ?_).trans ?_
    · rw [SetLike.GradeZero.coe_algebraMap, Submodule.coe_smul, Algebra.smul_def]
    · rw [← scalarSection]
      rfl

end GradedSections

variable (F : SexticEquation k)

private theorem sectionsRankEventually :
    ∀ᶠ n : ℕ in atTop,
      Module.finrank k (globalSectionsOverField k F.toSpec (F.twist n)) = Module.finrank k (F.grading n) := by
  let S := F.coordinateRing
  let G := integerGrading (S := S) F.grading
  obtain ⟨a,ha⟩ := Stacks.AlgebraicGeometry.ProjLargeDegrees.exists_bijective_degreeNToGlobalSections_of_isNoetherian
    F.grading G
  refine eventually_atTop.mpr ⟨a.toNat, fun n hn => ?_⟩
  let e : F.grading n ≃ G (n : ℤ) :=
    { toFun := fun x => ⟨x.val, by simpa [G, integerGrading_natCast, ProjectiveSpectrum.Proj.mem_homogeneousSubmodule] using x.2⟩
      invFun := fun x => ⟨x.val, by simpa [G, integerGrading_natCast, ProjectiveSpectrum.Proj.mem_homogeneousSubmodule] using x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have bij : Function.Bijective (sectionLinear F.grading n) :=
    (ha (n : ℤ) (by omega)).comp e.bijective
  exact (LinearEquiv.ofBijective _ bij).finrank_eq.symm

def twistPowerIso (h : SexticAdmissible F) (n : ℤ) :
    letI := F.invertible_twist h 1
    tensorPowModule F.model (F.twist 1) n ≅ F.twist n := by
  letI := F.invertible_twist h 1
  letI : (ProjTwistPowers.twistRight F.grading).IsEquivalence :=
    Stacks.RelativeVeryAmple.isEquivalence_tensorRightFunctor_of_isInvertibleModule F.model (F.twist 1)
  exact (ProjTwistPowers.nonempty_iso_of_shift (ProjTwistPowers.twistRight F.grading)
    (tensorPowModule F.model (F.twist 1)) F.twist (ProjTwistPowers.twistPowSuccIso F.grading)
    (fun j => F.twistProduct h j 1) (k := 1) (Stacks.Ample.tensorPowModuleOneIso F.model _) n).some

theorem hilbertCubic (h : SexticAdmissible F) :
    ∀ᶠ n : ℕ in atTop,
      6 * (Module.finrank k (globalSectionsOverField k F.toSpec (F.twist n)) : ℚ) =
        (n : ℚ)*(n+1)*(n+2) + 6*(n+1) := by
  filter_upwards [F.sectionsRankEventually, eventually_ge_atTop 6] with n hr hn
  obtain ⟨m,rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  rw [hr]
  have hc := congrArg (fun a : ℕ => (a : ℚ)) (hilbertFunction k F h m)
  have h₂ := congrArg (fun a : ℕ => (a : ℚ)) (Nat.ascFactorial_eq_factorial_mul_choose (m+5) 2)
  have h₃ := congrArg (fun a : ℕ => (a : ℚ)) (Nat.ascFactorial_eq_factorial_mul_choose (m+6) 3)
  norm_num [Nat.ascFactorial, Nat.factorial, Nat.add_assoc] at h₂ h₃
  push_cast at hc ⊢
  linear_combination 6 * hc + 3 * h₂ - h₃

private def sexticHilbertPolynomial : Polynomial ℚ :=
  1 + Polynomial.C (4/3 : ℚ) * Polynomial.X +
    Polynomial.C (1/2 : ℚ) * Polynomial.X ^ 2 +
    Polynomial.C (1/6 : ℚ) * Polynomial.X ^ 3

private lemma six_eval (x : ℚ) :
    6 * sexticHilbertPolynomial.eval x = x*(x+1)*(x+2) + 6*(x+1) := by
  simp [sexticHilbertPolynomial]
  ring

private theorem degreeEulerOfRanks {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProper s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (ample : Scheme.Modules.IsAmple X H)
    (ranks : ∀ᶠ n : ℕ in atTop, 6 * (Module.finrank k
      (globalSectionsOverField k s (tensorPowModule X H n)) : ℚ) =
      (n : ℚ)*(n+1)*(n+2) + 6*(n+1)) :
    selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 1 ∧
      ∀ n : ℤ, let E := tensorPowModule X H n
        letI := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k s E
        6 * eulerCharacteristic k s E = n*(n+1)*(n+2) + 6*(n+1) := by
  let T (n : ℤ) : X.Modules := Stacks.SheafOfModules.Invertible.tensorPower X.presheaf X.ringCatSheaf.2 H n
  let P (n : ℤ) : X.Modules := tensorPowModule X H n
  let e (n : ℤ) : T n ≅ P n := Stacks.PowerFamilyBridge.tensorPowerModuleIso X H n
  let coh (n : ℤ) : (T n).IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k s _
  let χ (n : ℤ) := @eulerCharacteristic k _ X s _ (T n) (coh n)
  obtain ⟨p, -, values, lead⟩ := tensorEulerPolynomialWithDegree s 3 hd H
  let O := SheafOfModules.unit X.ringCatSheaf
  have hO : O.IsCoherent := Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k s
  obtain ⟨N,hN⟩ := Scheme.Modules.hasEventualTwistCohomologyVanishing_of_isAmple H s
    ample O hO
  have high : p = sexticHilbertPolynomial := by
    apply Polynomial.eq_of_eventually_eval_natCast_eq
    filter_upwards [ranks, eventually_ge_atTop N] with n hn hNn
    have van (q : ℕ) (hq : 0 < q) : CategoryTheory.Limits.IsZero (cohomologyOverField k s (T n) q) := by
      let iso := Stacks.SheafOfModules.Invertible.tensorProductLeftUnitor X.presheaf X.ringCatSheaf.2 (T n)
      have hz := (hN n q hNn hq).of_iso
        (((SheafOfModules.evaluation X.ringCatSheaf (op ⊤)).rightDerived q).mapIso iso.symm)
      exact (ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of k)).inv ≫ s.appLE ⊤ ⊤ (by simp)).hom).map_isZero hz
    have chi : χ n = (Module.finrank k (cohomologyOverField k s (T n) 0) : ℤ) :=
      finsum_alternating_finrank_cohomologyOverField_eq_finrank_zero k s _ van
    have rank : Module.finrank k (cohomologyOverField k s (T n) 0) =
        Module.finrank k (globalSectionsOverField k s (P n)) :=
      (finrank_cohomologyOverField_eq_of_iso k s (e n) 0).trans (finrank_globalSectionsOverField k s _).symm
    change 6 * (Module.finrank k (globalSectionsOverField k s (P n)) : ℚ) = _ at hn
    rw [rank] at chi
    have v : p.eval (n : ℚ) = (χ n : ℚ) := by simpa only [Int.cast_natCast] using values (n : ℤ)
    rw [chi, Int.cast_natCast] at v
    linarith [six_eval n]
  rw [high] at lead values
  constructor
  · norm_num [sexticHilbertPolynomial, Polynomial.coeff_X_pow, Polynomial.coeff_one, Nat.factorial] at lead
    exact lead
  · intro n
    let E := tensorPowModule X H n
    letI : E.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k s E
    have he : χ n = eulerCharacteristic k s E :=
      @eulerCharacteristic_eq_of_iso k _ X s _ (T n) E (coh n) _ (e n)
    have v : sexticHilbertPolynomial.eval (n : ℚ) = (χ n : ℚ) := values n
    rw [he] at v
    exact_mod_cast (by rw [← v]; exact six_eval n :
      6 * (eulerCharacteristic k s E : ℚ) = (n:ℚ)*(n+1)*(n+2)+6*(n+1))

/-- The leading term computes the cube of the actual polarization, and the same polynomial
computes Euler characteristics for every integral twist. -/
theorem degree_and_euler (h : SexticAdmissible F) :
    letI := F.isProper_toSpec
    letI := F.invertible_twist h 1
    let H := F.twist 1
    selfIntersectionNumber k F.toSpec (𝟙 F.model) 3 (F.model_dimension h).le H = 1 ∧
      ∀ n : ℤ, let E := tensorPowModule F.model H n
        letI := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k F.toSpec E
        6 * eulerCharacteristic k F.toSpec E = n*(n+1)*(n+2) + 6*(n+1) := by
  letI := F.isProper_toSpec
  letI := F.invertible_twist h 1
  apply degreeEulerOfRanks F.toSpec (F.model_dimension h) (F.twist 1) (F.ample_twist_one h)
  filter_upwards [F.hilbertCubic h] with n hn
  have eq := (finrank_globalSectionsOverField k F.toSpec _).trans
    ((finrank_cohomologyOverField_eq_of_iso k F.toSpec (F.twistPowerIso h n) 0).trans
      (finrank_globalSectionsOverField k F.toSpec _).symm)
  exact (congrArg (fun z : ℕ => 6 * (z : ℚ)) eq).trans hn

end
end FanoThreefolds.PanelB.DegreeOne.SexticEquation
