import DelPezzo.CastelnuovoGenericFibre
import StacksFrontier.AlgebraicGeometry.Curves.GenusZeroPositiveDegree.GorensteinConic
import StacksFrontier.AlgebraicGeometry.Duality.GorensteinSchemes.Regular
import StacksFrontier.AlgebraicGeometry.Curves.GenusZeroPositiveDegree.DegreeOneFromPoints
import StacksFrontier.AlgebraicGeometry.Curves.GenusZeroPositiveDegree.ProjectiveEmbedding
import StacksFrontier.AlgebraicGeometry.Curves.GenusZeroPositiveDegree.ProjectiveLineProperties
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.GaloisCohomology.TsenFunctionField
import StacksFrontier.AlgebraicGeometry.ProjectiveChart.HypersurfaceChart
import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceSections.HomogeneousRescale

open CategoryTheory AlgebraicGeometry TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart
open Stacks.ProjectiveChart

universe u

namespace DelPezzo

noncomputable section

private theorem dehom_eval_of_unitCoordinate {k : Type u} [Field k] {n : ℕ}
    (j : Fin (n + 1)) (b : Fin (n + 1) → k) (hj : b j = 1)
    (F : MvPolynomial (Fin (n + 1)) k) :
    MvPolynomial.eval (fun i => b (j.succAbove i)) (dehomCoeff k j F) =
      MvPolynomial.eval b F := by
  rw [dehomCoeff_eq_aeval]
  change MvPolynomial.aeval (fun i => b (j.succAbove i))
    (MvPolynomial.aeval (fun i => (finSuccEquiv' j i).elim 1 MvPolynomial.X) F) =
      MvPolynomial.aeval b F
  rw [MvPolynomial.comp_aeval_apply]
  congr 2
  funext i
  refine Fin.succAboveCases j ?_ (fun i => ?_) i
  · simp [hj]
  · simp

/-- A nonzero homogeneous zero of the equation of a plane curve gives a section of
the structure morphism of the actual closed subscheme. -/
theorem planeCurve_section_of_homogeneousZero {k : Type u} [Field k]
    (C : ProjectiveSpectrum.Proj.PlaneCurveData k) (a : Fin 3 → k)
    (ha : a ≠ 0) (hz : MvPolynomial.eval a C.F = 0) :
    ∃ σ : Spec (.of k) ⟶ C.Z, σ ≫ C.toSpec = 𝟙 _ := by
  classical
  letI : IsClosedImmersion C.i := C.isClosedImmersion
  obtain ⟨j, hj⟩ : ∃ j, a j ≠ 0 := by
    by_contra! h
    exact ha (funext h)
  let b := fun i => (a j)⁻¹ * a i
  have hb : b j = 1 := inv_mul_cancel₀ hj
  have hF : C.F.IsHomogeneous C.deg :=
    (MvPolynomial.mem_homogeneousSubmodule _ _).1 C.isHomogeneous
  have hbz : MvPolynomial.eval b C.F = 0 := by
    change MvPolynomial.eval₂ (RingHom.id k) (fun i => (a j)⁻¹ * a i) C.F = 0
    rw [hF.eval₂_const_mul]
    change (a j)⁻¹ ^ C.deg * MvPolynomial.eval a C.F = 0
    rw [hz, mul_zero]
  let β := fun i => b (j.succAbove i)
  have hβ : MvPolynomial.eval β (dehomCoeff k j C.F) = 0 :=
    (dehom_eval_of_unitCoordinate j b hb C.F).trans hbz
  let U := subschemeChart C.i j
  have hU : IsAffineOpen U := isAffineOpen_subschemeChart C.i j
  let J := Ideal.span {dehomCoeff k j C.F}
  have hJ : J ≤ RingHom.ker (MvPolynomial.eval β) :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hβ)
  let v := Ideal.Quotient.lift J (MvPolynomial.eval β) (fun _ hx => hJ hx)
  have hF' : C.F ∈ MvPolynomial.homogeneousSubmodule (Fin 3) k (C.deg • 1) := by
    simpa using C.isHomogeneous
  let e := chartQuotientEquiv C.i j C.F hF' C.span_eq
  let r : Γ(C.Z, U) ⟶ CommRingCat.of k := CommRingCat.ofHom (v.comp e.symm.toRingHom)
  have hmk (F : MvPolynomial (Fin 2) k) :
      e (Ideal.Quotient.mk J F) = chartPresentation C.i j F := by
    simp [e, J, chartQuotientEquiv]
  have hscalar : (Scheme.ΓSpecIso (.of k)).inv ≫ C.toSpec.appLE ⊤ U le_top ≫ r = 𝟙 _ := by
    ext t
    change v (e.symm ((C.toSpec.appLE ⊤ U le_top).hom ((Scheme.ΓSpecIso (.of k)).inv.hom t))) = t
    have hconst : (C.toSpec.appLE ⊤ U le_top).hom ((Scheme.ΓSpecIso (.of k)).inv.hom t) =
        e (Ideal.Quotient.mk J (MvPolynomial.C t)) :=
      (chartPresentation_C C.i j t).symm.trans (hmk _).symm
    rw [hconst, e.symm_apply_apply]
    exact MvPolynomial.eval_C _
  refine ⟨Spec.map r ≫ hU.fromSpec, ?_⟩
  rw [Category.assoc, ← IsAffineOpen.SpecMap_appLE_fromSpec C.toSpec (isAffineOpen_top _) hU le_top,
    IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv]
  simp only [← Spec.map_comp, Category.assoc, hscalar, Spec.map_id]

/-- A smooth proper curve of genus zero with constant field `k` is the projective line
over a `C₁` field. The field hypothesis supplies a point on its anticanonical conic. -/
theorem exists_iso_projectiveLine_of_genusZero_isCField (k : Type u) [Field k]
    (hK : IsCField k 1) {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsCurve k f]
    [IsProper f] [Smooth f] [IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop)]
    (hg : genus f = 0) :
    ∃ e : X ≅ Proj (polyGrading k 1), e.hom ≫ projToSpecCoeff k 1 = f := by
  letI : IsGorenstein X := AlgebraicGeometry.isGorenstein_of_isRegular X (isRegular_of_smooth_over_field f)
  obtain ⟨C, hd, e, he⟩ := exists_planeCurveData_deg_two_of_isGorenstein f hg
  have hF : C.F.IsHomogeneous 2 := hd ▸ (MvPolynomial.mem_homogeneousSubmodule _ _).1 C.isHomogeneous
  obtain ⟨a, ha, hz⟩ := hK.exists_nonzero_zero (d := 2) (by decide) (by decide) C.F hF
  obtain ⟨τ, hτ⟩ := planeCurve_section_of_homogeneousZero C a ha hz
  let σ := τ ≫ e.inv
  have hσ : σ ≫ f = 𝟙 _ := by
    change (τ ≫ e.inv) ≫ f = _
    rw [← he, Category.assoc, e.inv_hom_id_assoc, hτ]
  let p := IsLocalRing.closedPoint k
  obtain ⟨hcl, hdeg⟩ := isClosed_and_finrank_residueField_of_section f σ hσ p
  have hdim : topologicalKrullDim X = 1 := IsCurve.topologicalKrullDim_eq_one (f := f)
  have hnorm : IsIntegrallyClosed (X.presheaf.stalk (σ p)) := by
    letI := isRegularLocalRing_stalk_of_smooth_over_field f (σ p)
    exact isIntegrallyClosed_of_isRegularLocalRing _
  obtain ⟨L, hL, hLdeg⟩ := exists_invertibleCurveDegree_eq_one_of_gcd f hdim.le
    (n := 1) (fun _ => σ p) (fun _ => hcl) (fun _ => hnorm) (by
      simp only [Finset.univ_unique, Finset.gcd_singleton]
      rw [hdeg]
      rfl)
  exact exists_iso_projectiveLine_of_invertibleCurveDegree_eq_one f hdim hg L hLdeg

/-- Tsen's theorem for the actual residue field used by the generic fibre of a
pencil over polynomial projective one-space. -/
theorem isCField_projectiveLine_genericResidueField (k : Type u) [Field k] [IsAlgClosed k] :
    IsCField ((AlgebraicGeometry.Proj (polyGrading k 1)).residueField (genericPoint _)) 1 := by
  let p := projToSpecCoeff k 1
  letI : IsProper p := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 1
  letI : AlgebraicGeometry.IsVariety k p := ⟨⟩
  have hd : topologicalKrullDim (AlgebraicGeometry.Proj (polyGrading k 1)) = (1 : ℕ) :=
    Stacks.ProjectiveSpace.topologicalKrullDim_proj_fin k (r := 2) two_pos
  exact (isCField_functionField k p (r := 1) hd).of_ringEquiv (genericResidueEquiv _)

/-- A pencil with smooth proper genus-zero generic curve and no new constants is
birational over the original algebraically closed field to the projective plane. -/
theorem birationalOver_projectivePlane_of_genusZeroPencil (k : Type u) [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Proj (polyGrading k 1))
    [IsDominant f] [LocallyOfFiniteType (f ≫ projToSpecCoeff k 1)] :
    let η := genericPoint (AlgebraicGeometry.Proj (polyGrading k 1))
    let K := (AlgebraicGeometry.Proj (polyGrading k 1)).residueField η
    let g := f.fiberToSpecResidueField η
    IsCurve K g → IsProper g → Smooth g → IsIso ((Scheme.ΓSpecIso K).inv ≫ g.appTop) →
      genus g = 0 → Scheme.BirationalOver (f ≫ projToSpecCoeff k 1) (projToSpecCoeff k 2) := by
  intro η K g hcurve hproper hsmooth hconstants hgenus
  obtain ⟨e, he⟩ := exists_iso_projectiveLine_of_genusZero_isCField K
    (isCField_projectiveLine_genericResidueField k) g hgenus
  exact birationalOver_projectivePlane_of_rationalPencil k f (e.hom.birationalOver _ _ he)

end

end DelPezzo
