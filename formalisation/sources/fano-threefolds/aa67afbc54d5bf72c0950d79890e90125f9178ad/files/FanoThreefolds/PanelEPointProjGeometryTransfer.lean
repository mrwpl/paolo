import FanoThreefolds.PanelEPointProjAtlasCoefficients
import FanoThreefolds.PanelEPointChartDimension
import Mathlib.RingTheory.Etale.Descent
import StacksFrontier.AlgebraicGeometry.Properties.Dimension

open CategoryTheory AlgebraicGeometry
open Stacks.ProjectiveChart Stacks.HomogeneousIdeal
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open scoped TensorProduct

noncomputable section
namespace FanoThreefolds.PanelE.PointProjAtlas

universe u v
variable {k : Type u} [Field k] {n m : ℕ}
    (d : Fin m → ℕ) (F : ∀ a, polyGrading k n (d a))

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra chartAlgebra

/-- The smoothness tests use the original structure morphism on all the
standard affine opens of the specified polynomial quotient. -/
theorem smooth_iff_standardCharts :
    Smooth (quotientInclusion (equationsIdeal d F) ≫ projToSpecCoeff k n) ↔
    ∀ i, Algebra.Smooth k (chartSections d F i) := by
  let j := quotientInclusion (equationsIdeal d F)
  let s := j ≫ projToSpecCoeff k n
  let γ : k ≃+* Γ(Spec (.of k),⊤) := (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv
  let ψ (i : Fin (n+1)) := (s.appLE ⊤ (subschemeChart j i) le_top).hom
  have structureMap (i : Fin (n+1)) :
      (ψ i).comp γ.toRingHom = algebraMap k (chartSections d F i) := by
    ext a
    exact (chartAlgebra_overField d F i a).symm
  constructor
  · intro h i
    letI : Smooth s := h
    have hψ := s.smooth_appLE (isAffineOpen_top _) (isAffineOpen_subschemeChart j i) le_top
    have hγ := RingHom.Smooth.respectsIso.2 (ψ i) γ hψ
    rwa [structureMap, RingHom.smooth_algebraMap] at hγ
  · intro h
    refine HasRingHomProperty.of_iSup_eq_top (P := @Smooth) (Q := RingHom.Smooth)
      (fun i : Fin (n+1) => ⟨subschemeChart j i, isAffineOpen_subschemeChart j i⟩)
      (iSup_subschemeChart_eq_top j) fun i => ?_
    have hγ : RingHom.Smooth ((ψ i).comp γ.toRingHom) := by
      rw [structureMap, RingHom.smooth_algebraMap]
      exact h i
    have hψ := RingHom.Smooth.respectsIso.2 _ γ.symm hγ
    rwa [RingHom.comp_assoc, show γ.toRingHom.comp γ.symm.toRingHom = RingHom.id _ from
      RingHom.ext fun a => γ.apply_symm_apply a, RingHom.comp_id] at hψ

/-- Smoothness of the actual projective quotient is preserved and reflected
even when its field and its scalar extension live in different universes. -/
theorem smooth_iff_coefficientExtension (K : Type v) [Field K] [Algebra k K] :
    Smooth (quotientInclusion (equationsIdeal d F) ≫ projToSpecCoeff k n) ↔
    Smooth (quotientInclusion (equationsIdeal d (extendForms d F (algebraMap k K))) ≫
      projToSpecCoeff K n) := by
  rw [smooth_iff_standardCharts, smooth_iff_standardCharts]
  constructor
  · intro h i
    letI := h i
    exact Algebra.Smooth.of_equiv (chartScalarExtension d F K i)
  · intro h i
    letI := h i
    letI : Algebra.Smooth K (K ⊗[k] chartSections d F i) :=
      Algebra.Smooth.of_equiv (chartScalarExtension d F K i).symm
    exact Algebra.Smooth.of_smooth_tensorProduct_of_faithfullyFlat K

/-- Dimension of the polynomial quotient is the supremum of the Krull
dimensions of its standard chart rings. -/
theorem dimension_eq_standardCharts :
    topologicalKrullDim (AlgebraicGeometry.Proj (quotientGrading (equationsIdeal d F))) =
      ⨆ i, ringKrullDim (chartSections d F i) := by
  let j := quotientInclusion (equationsIdeal d F)
  let U := subschemeChart j
  have affine (i : Fin (n+1)) := isAffineOpen_subschemeChart j i
  have du (i : Fin (n+1)) : topologicalKrullDim (U i).toScheme = ringKrullDim (chartSections d F i) :=
    (IsHomeomorph.topologicalKrullDim_eq _ (affine i).isoSpec.hom.homeomorph.isHomeomorph).trans
      (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _)
  apply le_antisymm
  · rw [topologicalKrullDim_eq_iSup_krullDimOfRing_stalk]
    refine iSup_le fun x => ?_
    have mem : x ∈ ⨆ i, U i := by rw [iSup_subschemeChart_eq_top]; trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp mem
    let f := (affine i).fromSpec
    letI : IsOpenImmersion f := (affine i).isOpenImmersion_fromSpec
    have covered : x ∈ Set.range f := by
      change x ∈ Set.range (affine i).fromSpec
      rw [(affine i).range_fromSpec]
      exact hi
    obtain ⟨z,rfl⟩ := covered
    rw [((asIso (f.stalkMap z)).commRingCatIsoToRingEquiv).ringKrullDim]
    apply le_trans (le_iSup (fun y : Spec (.of (chartSections d F i)) =>
      ringKrullDim ((Spec (.of (chartSections d F i))).presheaf.stalk y)) z)
    rw [← topologicalKrullDim_eq_iSup_krullDimOfRing_stalk]
    exact (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (chartSections d F i)).le.trans
      (le_iSup (fun a => ringKrullDim (chartSections d F a)) i)
  · refine iSup_le fun i => ?_
    exact (du i).symm.le.trans (U i).ι.isOpenEmbedding.isInducing.topologicalKrullDim_le

/-- The dimensions of corresponding projective quotients agree, allowing
empty charts and nonreduced equations. -/
theorem dimension_eq_coefficientExtension (K : Type v) [Field K] [Algebra k K] :
    topologicalKrullDim (AlgebraicGeometry.Proj (quotientGrading (equationsIdeal d F))) =
    topologicalKrullDim (AlgebraicGeometry.Proj (quotientGrading
      (equationsIdeal d (extendForms d F (algebraMap k K))))) := by
  rw [dimension_eq_standardCharts d F, dimension_eq_standardCharts d (extendForms d F (algebraMap k K))]
  refine iSup_congr fun i => ?_
  letI : Algebra.FiniteType k (chartSections d F i) :=
    Algebra.FiniteType.of_surjective (chartSectionsAlgEquiv d F i).toAlgHom
      (chartSectionsAlgEquiv d F i).surjective
  exact (pointBase_chartDimension_fieldExtension k K _).symm.trans
    (chartScalarExtension d F K i).toRingEquiv.ringKrullDim

end FanoThreefolds.PanelE.PointProjAtlas
