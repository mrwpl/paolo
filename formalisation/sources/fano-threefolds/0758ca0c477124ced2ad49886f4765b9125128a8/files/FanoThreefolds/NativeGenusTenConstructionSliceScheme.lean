import FanoThreefolds.NativeGenusTenConstructionSliceQuotient
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportSpecialization
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.ChowDegree

open AlgebraicGeometry CategoryTheory Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
universe u
namespace FanoThreefolds.PanelE.GenusTen.Adjoint.Slice
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
  MvPolynomial.gradedAlgebra
noncomputable section
variable (k : Type u) [Field k]

abbrev scheme := (cut (rows k)).subscheme
abbrev inclusion := (cut (rows k)).subschemeι
abbrev base := inclusion k ≫ projToSpecCoeff k 13
abbrev baseRing := ((Scheme.ΓSpecIso (.of k)).inv ≫ (base k).appTop).hom

theorem slice_kernel : (inclusion k).ker = cut (rows k) :=
  Scheme.IdealSheafData.ker_subschemeι _

theorem global_section_algebra :
    ∃ e : ChartAlgebra k ≃+* Γ(scheme k, ⊤), ∀ a : k, e (algebraMap k _ a) = baseRing k a := by
  obtain ⟨e, h⟩ := global_chart k (inclusion k) (slice_kernel k)
  have top : (base k).appLE ⊤ ⊤ le_top = (base k).appTop :=
    (base k).appLE_eq_app (U := ⊤)
  refine ⟨e, fun a => ?_⟩
  have eqn : e (algebraMap k _ a) =
      ((base k).appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (.of k)).inv.hom a) :=
    (DFunLike.congr_fun h a).symm
  exact eqn.trans (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom top) _)

/-- The scheme of the five homogeneous cuts is affine over the original field. -/
theorem affine_realization :
    ∃ e : scheme k ≅ Spec (.of (ChartAlgebra k)),
      e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k (ChartAlgebra k))) = base k := by
  have affine := isAffineOpen_subschemeChart (inclusion k) 0
  rw [slice_chart_top (inclusion k) (slice_kernel k)] at affine
  letI : IsAffine ((⊤ : (scheme k).Opens).toScheme) := affine
  letI : IsAffine (scheme k) := IsAffine.of_isIso (scheme k).topIso.inv
  obtain ⟨e, he⟩ := global_section_algebra k
  let coeff := CommRingCat.ofHom (algebraMap k (ChartAlgebra k))
  let a := e.toCommRingCatIso
  have comm : coeff ≫ a.hom = (Scheme.ΓSpecIso (.of k)).inv ≫ (base k).appTop := by
    ext c
    exact he c
  refine ⟨(scheme k).isoSpec ≪≫ Scheme.Spec.mapIso a.op, ?_⟩
  change ((scheme k).toSpecΓ ≫ Spec.map a.hom) ≫ Spec.map coeff = base k
  rw [Category.assoc, ← Spec.map_comp, comm, Spec.map_comp, ← Category.assoc,
    ← Scheme.toSpecΓ_naturality, Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

theorem etale_test_slice [CharZero k] : Etale (base k) := by
  obtain ⟨e, triangle⟩ := affine_realization k
  let c := Spec.map (CommRingCat.ofHom (algebraMap k (ChartAlgebra k)))
  letI : Etale c := HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr (chart_etale k))
  exact triangle ▸ (inferInstance : Etale (e.hom ≫ c))

theorem smooth_test_slice [CharZero k] :
    Smooth (base k) ∧ topologicalKrullDim (scheme k) = (0 : ℕ) := by
  letI := etale_test_slice k
  obtain ⟨e, _⟩ := affine_realization k
  letI : Nontrivial (ChartAlgebra k) :=
    Module.nontrivial_of_finrank_pos (R := k) (by rw [chart_rank]; decide)
  letI : Nonempty (scheme k) := (inferInstance : Nonempty (Spec (.of (ChartAlgebra k)))).map e.inv.base
  exact ⟨inferInstance, topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field 0 (base k)⟩

/-- The numerical intersection in dimension zero counts the actual length
of the five-row projective slice, including scheme multiplicities. -/
theorem test_intersection_eighteen (hd : topologicalKrullDim (scheme k) ≤ (0 : ℕ))
    (L : Fin 0 → (AlgebraicGeometry.Proj (polyGrading k 13)).Modules)
    [hL : ∀ a : Fin 0, AlgebraicGeometry.SheafOfModules.IsInvertible
      (AlgebraicGeometry.Proj (polyGrading k 13)).presheaf
      (AlgebraicGeometry.Proj (polyGrading k 13)).ringCatSheaf.2 (L a)] :
    @intersectionNumber k _ _ _ (projToSpecCoeff k 13) _ (inclusion k) _ 0 hd L hL = 18 := by
  refine (@intersectionNumber_zero_eq_finrank_globalSections k _ _ _ (projToSpecCoeff k 13) _
    (inclusion k) _ hd L hL).trans ?_
  let κ := baseRing k
  letI : Algebra k Γ(scheme k, ⊤) := κ.toAlgebra
  change (Module.finrank k Γ(scheme k, ⊤) : ℤ) = 18
  obtain ⟨e, he⟩ := global_section_algebra k
  let a : ChartAlgebra k ≃ₐ[k] Γ(scheme k, ⊤) := { __ := e, commutes' := he }
  exact_mod_cast a.toLinearEquiv.finrank_eq.symm.trans (chart_rank k)

end
end FanoThreefolds.PanelE.GenusTen.Adjoint.Slice
