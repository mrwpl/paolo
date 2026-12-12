import FanoThreefolds.NativeGenusSevenConstructionPentagonChart
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportSpecialization
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.ChowDegree

open AlgebraicGeometry CategoryTheory Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
universe u
namespace FanoThreefolds.PanelE.GenusSeven.Pentagon
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff MvPolynomial.gradedAlgebra
noncomputable section
variable (k : Type u) [Field k]

abbrev base := inclusion k ≫ projToSpecCoeff k 15
abbrev baseRing := ((Scheme.ΓSpecIso (.of k)).inv ≫ (base k).appTop).hom

theorem global_section_algebra :
    ∃ e : RootAlgebra k ≃+* Γ(Slice k,⊤), ∀ c : k, e (algebraMap k _ c) = baseRing k c := by
  let U := subschemeChart (inclusion k) (0 : Fin 16)
  let a := (actualChart k).trans (affineEquiv k).toRingEquiv
  have hc (c : k) : a (testMap k (MvPolynomial.C c)) = algebraMap k _ c :=
    (congrArg (affineEquiv k) (actualChart_scalar k c)).trans ((affineEquiv k).commutes c)
  have chart : ∃ e : RootAlgebra k ≃+* Γ(Slice k,U), ∀ c : k,
      e (algebraMap k _ c) = ((base k).appLE ⊤ U le_top).hom ((Scheme.ΓSpecIso (.of k)).inv.hom c) := by
    refine ⟨a.symm,fun c => ?_⟩
    exact ((congrArg a.symm (hc c)).symm.trans (a.symm_apply_apply _)).trans (chartPresentation_C (inclusion k) 0 c)
  rw [show U = ⊤ from scalar_open_top k] at chart
  obtain ⟨e,he⟩ := chart
  have top : (base k).appLE ⊤ ⊤ le_top = (base k).appTop :=
    (base k).appLE_eq_app (U := ⊤)
  exact ⟨e,fun c => (he c).trans (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom top) _)⟩

theorem affine_realization :
    ∃ e : Slice k ≅ Spec (.of (RootAlgebra k)),
      e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k (RootAlgebra k))) = base k := by
  letI : IsAffine (Slice k) := slice_affine k
  obtain ⟨e, he⟩ := global_section_algebra k
  let coeff := CommRingCat.ofHom (algebraMap k (RootAlgebra k))
  let a := e.toCommRingCatIso
  have comm : coeff ≫ a.hom = (Scheme.ΓSpecIso (.of k)).inv ≫ (base k).appTop := by
    ext c
    exact he c
  refine ⟨(Slice k).isoSpec ≪≫ Scheme.Spec.mapIso a.op,?_⟩
  change ((Slice k).toSpecΓ ≫ Spec.map a.hom) ≫ Spec.map coeff = base k
  rw [Category.assoc,←Spec.map_comp,comm,Spec.map_comp,←Category.assoc,←Scheme.toSpecΓ_naturality,
    Category.assoc,toSpecΓ_SpecMap_ΓSpecIso_inv,Category.comp_id]

theorem smooth_test_slice [CharZero k] : Smooth (base k) ∧ topologicalKrullDim (Slice k) = (0 : ℕ) := by
  obtain ⟨e, triangle⟩ := affine_realization k
  let c := Spec.map (CommRingCat.ofHom (algebraMap k (RootAlgebra k)))
  letI : Etale c := HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr (root_etale k))
  letI : Etale (base k) := triangle ▸ (inferInstance : Etale (e.hom ≫ c))
  letI : Nontrivial (RootAlgebra k) := Module.nontrivial_of_finrank_pos (R := k) (by rw [root_rank]; decide)
  letI : Nonempty (Slice k) := (inferInstance : Nonempty (Spec (.of (RootAlgebra k)))).map e.inv.base
  exact ⟨inferInstance, topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field 0 (base k)⟩

/-- The genuine dimension-zero intersection of the actual ten-hyperplane
Cartan section counts twelve in the polynomial P¹⁵ of the supplied model. -/
theorem test_intersection_twelve (hd : topologicalKrullDim (Slice k) ≤ (0 : ℕ))
    (L : Fin 0 → (AlgebraicGeometry.Proj (polyGrading k 15)).Modules)
    [hL : ∀ a : Fin 0, AlgebraicGeometry.SheafOfModules.IsInvertible
      (AlgebraicGeometry.Proj (polyGrading k 15)).presheaf
      (AlgebraicGeometry.Proj (polyGrading k 15)).ringCatSheaf.2 (L a)] :
    @intersectionNumber k _ _ _ (projToSpecCoeff k 15) _ (inclusion k) _ 0 hd L hL = 12 := by
  refine (@intersectionNumber_zero_eq_finrank_globalSections k _ _ _ (projToSpecCoeff k 15) _
    (inclusion k) _ hd L hL).trans ?_
  let κ := baseRing k
  letI : Algebra k Γ(Slice k,⊤) := κ.toAlgebra
  change (Module.finrank k Γ(Slice k,⊤) : ℤ) = 12
  obtain ⟨e,he⟩ := global_section_algebra k
  let a : RootAlgebra k ≃ₐ[k] Γ(Slice k,⊤) := { __ := e, commutes' := he }
  exact_mod_cast a.toLinearEquiv.finrank_eq.symm.trans (root_rank k)

end
end FanoThreefolds.PanelE.GenusSeven.Pentagon
