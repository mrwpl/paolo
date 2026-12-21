import DelPezzo.CastelnuovoHypersurfaceFamily
import DelPezzo.CastelnuovoSurfaceRefinement
import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionIntegral
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.HypersurfaceCohomology
import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.ComparisonNatural
import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Smooth

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open Stacks.ProjectiveCohomology Stacks.Divisors

universe u

noncomputable section

namespace DelPezzo

namespace LowDegreeIncidence.Cubic

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance_reducible] ProjectiveSpectrum.top
attribute [local implicit_reducible] TopCat.Sheaf sheafCompose AlgebraicGeometry.Proj

variable {k : Type u} [Field k]

theorem familyIdeal_isEffectiveCartierDivisor (a : Fin 20 → k)
    (ha : (homogeneousForm a : MvPolynomial (Fin 4) k) ≠ 0) :
    IsEffectiveCartierDivisor (familyIdeal a) := by
  letI := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 3
  letI := ProjectiveSpectrum.Proj.algebraicGeometry_isInvertible_twistingSheaf (polyGrading k 3)
    (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin 4) k) (3 : ℤ)
  apply isEffectiveCartierDivisor_zeroScheme_of_ne_zero
  exact Stacks.ProjectiveSpace.Cohomology.degreeSection_ne_zero k 3 3 (homogeneousForm a) ha

/-- Around each nonzero smooth cubic the actual family of cubics over coefficient
space is smooth and proper. This includes the chosen coefficient vector itself. -/
theorem exists_mem_open_smooth_proper_family (a : Fin 20 → k)
    (ha : (homogeneousForm a : MvPolynomial (Fin 4) k) ≠ 0) [Smooth (familyToBase a)] :
    let x := (X : Fin 20 → MvPolynomial (Fin 20) k)
    let t := Spec.map (CommRingCat.ofHom (MvPolynomial.eval a))
    ∃ U : (Spec (.of (MvPolynomial (Fin 20) k))).Opens, t (IsLocalRing.closedPoint k) ∈ U ∧
      Smooth (familyToBase x ∣_ U) ∧ IsProper (familyToBase x ∣_ U) := by
  intro x t
  let R := MvPolynomial (Fin 20) k
  let p := Spec.map (CommRingCat.ofHom (C : k →+* R))
  let f := projModelToSpec R 3
  let q := familyToBase x
  let s := IsLocalRing.closedPoint k
  have ht : t ≫ p = 𝟙 _ := by
    have hc : (MvPolynomial.eval a).comp (C : k →+* R) = RingHom.id k := RingHom.ext fun b => by simp
    change Spec.map (CommRingCat.ofHom (MvPolynomial.eval a)) ≫ Spec.map (CommRingCat.ofHom (C : k →+* R)) = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hc]
    exact Spec.map_id _
  letI : Smooth f := by
    change Smooth (projModelToSpec R 3)
    rw [← projToSpecCoeff_eq_projModelToSpec R 3]
    exact Stacks.AlgebraicGeometry.ProjPolyChart.smooth_projToSpecCoeff R 3
  letI : IsProper q := familyToBase_isProper x
  letI : IsLocallyNoetherian (Spec (.of R)) := inferInstanceAs (IsLocallyNoetherian (Spec (.of (MvPolynomial (Fin 20) k))))
  letI : LocallyOfFinitePresentation q := inferInstanceAs (LocallyOfFinitePresentation (familyToBase x))
  have heval : (MvPolynomial.eval a) ∘ x = a := funext fun i => MvPolynomial.eval_X i
  have hj : IsEffectiveCartierDivisor ((familyIdeal x).comap (projModelMap 3 (MvPolynomial.eval a))) := by
    rw [familyIdeal_comap, heval]
    exact familyIdeal_isEffectiveCartierDivisor a ha
  have hC := cartierFibre_of_cartesian_rationalSection p t ht f _ _
    (isPullback_projModelToSpec R k 3 (MvPolynomial.eval a)).flip (familyIdeal x) hj
  have hprincipal : IsLocallyPrincipal (familyIdeal x) := by
    letI := ProjectiveSpectrum.Proj.algebraicGeometry_isInvertible_twistingSheaf (polyGrading R 3)
      (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin 4) R) (3 : ℤ)
    exact AlgebraicGeometry.isLocallyPrincipal_zeroScheme (AlgebraicGeometry.Proj (polyGrading R 3))
      (twistingSheaf (polyGrading R 3) 3) (degreeSection (polyGrading R 3) 3 (homogeneousForm x))
  obtain ⟨V, hV, hf⟩ := exists_mem_open_flat_of_cartierFibre f (familyIdeal x) hprincipal _ hC
  letI : Flat (q ∣_ V) := hf
  obtain ⟨i, hi⟩ := exists_isPullback_evaluation a
  obtain ⟨tV, iV, htV, _, hVpb⟩ := exists_isPullback_member_restrict q t (familyToBase a) i hi V hV
  obtain ⟨W, hW, hsm⟩ := exists_mem_open_smooth_of_cartesian_member (q ∣_ V) tV iV
    (familyToBase a) hVpb s
  refine ⟨V.ι ''ᵁ W, ?_, (MorphismProperty.arrow_mk_iso_iff @Smooth (morphismRestrictRestrict q V W)).mp hsm,
    inferInstanceAs (IsProper (q ∣_ V.ι ''ᵁ W))⟩
  exact ⟨tV s, hW, (congrArg (fun g : Spec (.of k) ⟶ Spec (.of R) => g s) htV)⟩

end LowDegreeIncidence.Cubic

end DelPezzo
