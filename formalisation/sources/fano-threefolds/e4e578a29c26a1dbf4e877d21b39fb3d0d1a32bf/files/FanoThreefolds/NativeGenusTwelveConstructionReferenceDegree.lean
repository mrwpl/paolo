import FanoThreefolds.NativeGenusTwelveConstructionReferenceCuts
import FanoThreefolds.NativeGenusTwelveConstructionReferenceSliceAlgebra
import FanoThreefolds.PanelGIntersectionRestriction
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.ChowDegree

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart
open FanoThreefolds.PanelG.RegularCut
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
universe u
namespace FanoThreefolds.PanelE.GenusTwelve.Reference
noncomputable section
attribute [local instance] cutBaseInvertible cutTwistInvertible
  FanoThreefolds.recognitionDivisorInvertible MvPolynomial.gradedAlgebra
  Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

variable (k : Type u) [Field k]

theorem cellEquiv_C (c : Column) (a : k) :
    cellEquiv k c (coefficient k c a) = chartPresentation (inclusion k) (position c) (C a) := by
  have h : quotientMap (net k) c (C a) = coefficient k c a := quotientMap_C _ _ _
  rw [← h]
  exact suppliedChart_apply (inclusion k) (net k) (memberKer k) c (C a)

theorem pRead_C (a : k) :
    pRead k (chartPresentation (inclusion k) (position p) (C a)) = C a := by
  rw [← cellEquiv_C,pRead,RingEquiv.trans_apply,RingEquiv.symm_apply_apply]
  exact DFunLike.congr_fun (p_equiv k).choose_spec.1 a

theorem qRead_C (a : k) :
    qRead k (chartPresentation (inclusion k) (position q) (C a)) = qCoef k a := by
  rw [← cellEquiv_C,qRead,RingEquiv.trans_apply,RingEquiv.symm_apply_apply]
  exact DFunLike.congr_fun (q_equiv k).choose_spec.1 a

theorem cutFrom_C {Z : Scheme.{u}} (j : Z ⟶ Plane k) [IsClosedImmersion j]
    (l : LinearForm k) {A : Type u} [CommRing A] (e : Γ(Z,cell j q) ≃+* A) (a : k) :
    cutFrom j l e (e (chartPresentation j (position q) (C a))) =
      chartPresentation (cutMap j l) (position q) (C a) := by
  change restrict j l q (e.symm (e _)) = _
  rw [RingEquiv.symm_apply_apply]
  exact DFunLike.congr_fun (restrict_comp j l q) (C a)

theorem bRead_C (a : k) :
    bRead k (chartPresentation (boundaryEmbedding k) (position q) (C a)) = C a := by
  have h := cutFrom_C k (inclusion k) (axis k p) (qRead k) a
  rw [qRead_C] at h
  have coeff : bRead k (qToBoundary k (qCoef k a)) = C a :=
    ((boundary_equiv k).choose_spec (qCoef k a)).trans (bEval_C k a)
  exact (congrArg (bRead k) h.symm).trans coeff

theorem curveMap_C (a : k) :
    curveMap k (C a) = chartPresentation (curveEmbedding k) (position q) (C a) := by
  have h := cutFrom_C k (boundaryEmbedding k) (axis k r) (bRead k) a
  rw [bRead_C] at h
  exact h

abbrev sliceMap : BRing k →+* sliceRing k :=
  (restrict (curveEmbedding k) (lastRow k) q).comp (curveMap k)

theorem sliceMap_C (a : k) :
    sliceMap k (C a) = chartPresentation (sliceEmbedding k) (position q) (C a) := by
  rw [sliceMap,RingHom.comp_apply,curveMap_C]
  exact DFunLike.congr_fun (restrict_comp (curveEmbedding k) (lastRow k) q) (C a)

theorem sliceMap_kernel : RingHom.ker (sliceMap k) = sliceRelations k := by
  have h : Ideal.span {readForm (curveEmbedding k) (lastRow k) q} =
      (Ideal.span {curveResidual k}).map (curveMap k) := by
    rw [Ideal.map_span,Set.image_singleton,curveMap_residual]
  rw [sliceMap,← RingHom.comap_ker,restrict_kernel,h,
    Ideal.comap_map_of_surjective' _ (curveMap_surjective k),curveMap_kernel] <;> rfl

private theorem sliceMap_surjective : Function.Surjective (sliceMap k) :=
  (restrict_surjective (curveEmbedding k) (lastRow k) q).comp (curveMap_surjective k)

theorem slice_equiv :
    ∃ e : Root k ≃+* sliceRing k, ∀ a, e (algebraMap k _ a) =
      chartPresentation (sliceEmbedding k) (position q) (C a) := by
  obtain ⟨e,h⟩ := GenusNine.exists_presentation_equiv
    (A := BRing k) (B := Root k) (C := sliceRing k) (rootMap k) (sliceMap k)
    (rootMap_surjective k) (sliceMap_surjective k)
    ((rootMap_kernel k).trans (sliceMap_kernel k).symm)
  refine ⟨e,fun a => ?_⟩
  have v := h (C a)
  rw [rootMap_C,sliceMap_C] at v
  exact v

abbrev sliceCoefficient := ((Scheme.ΓSpecIso (.of k)).inv ≫ (sliceBase k).appTop).hom

/-- The whole projective slice has the computed algebra of global functions
with its original k-algebra structure. -/
theorem slice_global [CharZero k] :
    ∃ e : Root k ≃+* Γ(slice k,⊤), ∀ a, e (algebraMap k _ a) = sliceCoefficient k a := by
  let U := cell (sliceEmbedding k) q
  obtain ⟨e,he⟩ := slice_equiv k
  have h : ∃ E : Root k ≃+* Γ(slice k,U), ∀ a, E (algebraMap k _ a) =
      ((sliceBase k).appLE ⊤ U le_top).hom ((Scheme.ΓSpecIso (.of k)).inv.hom a) :=
    ⟨e,fun a => (he a).trans (chartPresentation_C (sliceEmbedding k) (position q) a)⟩
  have top : U = ⊤ := slice_top k
  rw [top,show (sliceBase k).appLE ⊤ ⊤ le_top = (sliceBase k).appTop from
    (sliceBase k).appLE_eq_app (U := ⊤)] at h
  exact h

theorem slice_degree [CharZero k] (hd : topologicalKrullDim (slice k) ≤ (0 : ℕ)) :
    power (sliceEmbedding k) 0 hd = 22 := by
  refine (intersectionNumber_zero_eq_finrank_globalSections k (projToSpecCoeff k orderedDimension)
    (sliceEmbedding k) hd (fun _ => twistingSheaf (polyGrading k orderedDimension) 1)).trans ?_
  letI : Algebra k Γ(slice k,⊤) := (sliceCoefficient k).toAlgebra
  change (Module.finrank k Γ(slice k,⊤) : ℤ) = 22
  obtain ⟨e,he⟩ := slice_global k
  let a : Root k ≃ₐ[k] Γ(slice k,⊤) := { __ := e, commutes' := he }
  exact_mod_cast a.toLinearEquiv.finrank_eq.symm.trans (root_rank k)

theorem degree [IsAlgClosed k] [CharZero k] :
    selfIntersectionNumber k (structureMap k) (𝟙 (member k)) 3 (dimension k).le
      (cutTwist (inclusion k) 1) = 22 := by
  obtain ⟨dz,hz⟩ := degree_by_slice k
  exact (intersectionNumber_restricted_source (projToSpecCoeff k orderedDimension) (inclusion k)
    3 (dimension k).le (fun _ => twistingSheaf (polyGrading k orderedDimension) 1)).symm.trans
    (hz.symm.trans (slice_degree k dz))

end
end FanoThreefolds.PanelE.GenusTwelve.Reference
