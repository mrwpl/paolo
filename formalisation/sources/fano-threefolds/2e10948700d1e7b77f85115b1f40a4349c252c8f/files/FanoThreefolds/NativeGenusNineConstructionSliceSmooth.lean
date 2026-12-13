import FanoThreefolds.NativeGenusNineConstructionSliceChartAlgebra

open AlgebraicGeometry CategoryTheory Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
universe u
namespace FanoThreefolds.PanelE.GenusNine.TestSlice
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff MvPolynomial.gradedAlgebra
variable (k : Type u) [Field k] [CharZero k]

noncomputable abbrev base := inclusion k ≫ projToSpecCoeff k 13
noncomputable abbrev baseRing := ((Scheme.ΓSpecIso (.of k)).inv ≫ (base k).appTop).hom

theorem global_section_algebra :
    ∃ e : SliceAlgebra k ≃+* Γ(sliceScheme k,⊤), ∀ a : k, e (algebraMap k _ a) = baseRing k a := by
  let U := subschemeChart (inclusion k) 0
  have chart : ∃ e : SliceAlgebra k ≃+* Γ(sliceScheme k,U), ∀ a : k,
      e (algebraMap k _ a) = ((base k).appLE ⊤ U le_top).hom ((Scheme.ΓSpecIso (.of k)).inv.hom a) := by
    refine ⟨(sliceComparison k).symm.trans (actualRing k),fun a => ?_⟩
    change actualRing k ((sliceComparison k).symm (coefficientHom k a)) = _
    rw [← sliceComparison_coeff, RingEquiv.symm_apply_apply,actualRing_constant]
    exact chartPresentation_C (inclusion k) 0 a
  rw [show U=⊤ from test_open_top k] at chart
  obtain ⟨e,coeff_eq⟩ := chart
  have top : (base k).appLE ⊤ ⊤ le_top = (base k).appTop :=
    Stacks.AlgebraicGeometry.ProjTwistChain.appLE_top_top _ _
  exact ⟨e,fun a => (coeff_eq a).trans (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom top) _)⟩

theorem affine_realization :
    ∃ e : sliceScheme k ≅ Spec (.of (SliceAlgebra k)),
      e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k (SliceAlgebra k))) = base k := by
  have affine := isAffineOpen_subschemeChart (inclusion k) 0
  rw [test_open_top] at affine
  letI : IsAffine ((⊤ : (sliceScheme k).Opens).toScheme) := affine
  letI : IsAffine (sliceScheme k) := IsAffine.of_isIso (sliceScheme k).topIso.inv
  obtain ⟨e,coeff_eq⟩ := global_section_algebra k
  let coeff := CommRingCat.ofHom (algebraMap k (SliceAlgebra k))
  let a := e.toCommRingCatIso
  have eqn : coeff ≫ a.hom = (Scheme.ΓSpecIso (.of k)).inv ≫ (base k).appTop := by ext x; exact coeff_eq x
  refine ⟨(sliceScheme k).isoSpec ≪≫ Scheme.Spec.mapIso a.op,?_⟩
  change ((sliceScheme k).toSpecΓ ≫ Spec.map a.hom) ≫ Spec.map coeff = base k
  rw [Category.assoc,←Spec.map_comp,eqn,Spec.map_comp,←Category.assoc,←Scheme.toSpecΓ_naturality,
    Category.assoc,toSpecΓ_SpecMap_ΓSpecIso_inv,Category.comp_id]

theorem smooth_test_slice : Smooth (base k) ∧ topologicalKrullDim (sliceScheme k) = (0 : ℕ) := by
  obtain ⟨e,tr⟩ := affine_realization k
  let c := Spec.map (CommRingCat.ofHom (algebraMap k (SliceAlgebra k)))
  letI : Etale c := HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr (slice_etale k))
  letI : Etale (base k) := tr ▸ (inferInstance : Etale (e.hom ≫ c))
  letI : Nontrivial (SliceAlgebra k) :=
    Module.nontrivial_of_finrank_pos (R := k) (by rw [slice_rank]; decide)
  letI : Nonempty (sliceScheme k) := (inferInstance : Nonempty (Spec (.of (SliceAlgebra k)))).map e.inv.base
  exact ⟨inferInstance,topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field 0 (base k)⟩

end FanoThreefolds.PanelE.GenusNine.TestSlice
