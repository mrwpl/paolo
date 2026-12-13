module
public import FanoThreefolds.APIGenusEightConstructionUnit18
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! Transport the affine Jacobian test along a chart presentation over the coefficient field.
This part does not involve Grassmannians or any of the fixed projective equations. -/
open AlgebraicGeometry CategoryTheory MvPolynomial
@[expose] public section
universe u
namespace FanoThreefolds.PanelE.API20261208.GenusEight.Jets
variable {k : Type u} [Field k] {σ : Type u} [Finite σ] {m : ℕ} {Y : Scheme.{u}}

noncomputable abbrev coeffEquiv (k : Type u) [Field k] : k ≃+* Γ(Spec (.of k),⊤) :=
  (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv

private theorem presentation_smooth {A B C : Type u} [CommRing A] [CommRing B] [CommRing C] [Algebra k C]
    (p : A →+* B) (g : k ≃+* A) (e : C ≃+* B) (comp : p.comp g.toRingHom = e.toRingHom.comp (algebraMap k C))
    (h : p.Smooth) : Algebra.Smooth k C := by
  have hs := RingHom.Smooth.respectsIso.1 _ e.symm (RingHom.Smooth.respectsIso.2 _ g h)
  rw [comp, ← RingHom.comp_assoc, show e.symm.toRingHom.comp e.toRingHom = RingHom.id _ from RingHom.ext e.symm_apply_apply, RingHom.id_comp] at hs
  exact RingHom.smooth_algebraMap.mp hs

variable (s : Y ⟶ Spec (.of k)) (U : Y.Opens) (f : Fin m → MvPolynomial σ k)
    (E : Ring f ≃+* Γ(Y,U))
    (comp : (s.appLE ⊤ U le_top).hom.comp (coeffEquiv k).toRingHom = E.toRingHom.comp (algebraMap k (Ring f)))

include comp in
theorem full_of_affine_expected (hu : IsAffineOpen U) {d : ℕ} (cnt : Nat.card σ = d+m)
    [Smooth s] (dim : topologicalKrullDim Y ≤ d) : Full f := by
  have hs := presentation_smooth _ (coeffEquiv k) E comp (s.smooth_appLE (isAffineOpen_top _) hu le_top)
  refine full_of_smooth _ cnt hs ?_
  rw [ringKrullDim_eq_of_ringEquiv E,← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  change topologicalKrullDim (Spec Γ(Y,U)) ≤ _
  rw [← IsHomeomorph.topologicalKrullDim_eq _ hu.isoSpec.hom.homeomorph.isHomeomorph]
  exact U.isOpen.isOpenEmbedding_subtypeVal.isInducing.topologicalKrullDim_le.trans dim

include comp in
theorem locally_of_affine_full [IsAlgClosed k] (h : Full f) :
    RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension (Nat.card σ-m)) (s.appLE ⊤ U le_top).hom := by
  let iso := RingHom.locally_respectsIso (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := Nat.card σ-m))
  have h' := iso.1 _ E (local_of_full f h)
  rw [←comp] at h'
  have r := iso.2 _ (coeffEquiv k).symm h'
  rwa [RingHom.comp_assoc,show (coeffEquiv k).toRingHom.comp (coeffEquiv k).symm.toRingHom = RingHom.id _ from RingHom.ext (coeffEquiv k).apply_symm_apply,RingHom.comp_id] at r

end FanoThreefolds.PanelE.API20261208.GenusEight.Jets
end
