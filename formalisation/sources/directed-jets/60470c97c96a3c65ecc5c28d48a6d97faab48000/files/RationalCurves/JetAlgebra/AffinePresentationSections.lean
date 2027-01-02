import RationalCurves.JetAlgebra.RelationQuotient
import MiyaokaMori.AlgebraicGeometry.Modules.QuasiCoherent.QuasicoherentAffineLocal
import MiyaokaMori.AlgebraicGeometry.Modules.Tensor.TensorSectionsHomBijectiveAffine

/-! Affine section facts used to compare the recursive coherent powers
with their polynomial ideals. Epimorphic section lifting here requires
quasi-coherence and an affine open; no global projective lift is asserted. -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory TensorProduct
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

theorem affine_epi_sections_surjective {Y : Scheme.{u}} {M N : Y.Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (φ : M ⟶ N) [Epi φ]
    (V : Y.affineOpens) : Function.Surjective (φ.app V.1) := by
  let S := ShortComplex.mk φ (0 : N ⟶ N) (comp_zero)
  have hS : S.Exact := (S.exact_iff_epi rfl).mpr inferInstance
  have he := (gammaAffine_exact_iff S).mp hS V
  intro x
  exact (he x).mp rfl

theorem affine_image_sections_lift {Y : Scheme.{u}} {M N : Y.Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (φ : M ⟶ N)
    (V : Y.affineOpens) (x : Γ(image φ,V.1)) :
    ∃ y : Γ(M,V.1), (factorThruImage φ).app V.1 y = x := by
  letI : (image φ).IsQuasicoherent := isQuasicoherent_image φ
  exact affine_epi_sections_surjective (factorThruImage φ) V x

theorem affine_tensor_frame_sections {Y : Scheme.{u}} {L M : Y.Modules}
    [L.IsQuasicoherent] [M.IsQuasicoherent] (V : Y.affineOpens)
    {e : Γ(L,V.1)} (he : IsFrame L V.1 e) (x : Γ(L ⊗ M,V.1)) :
    ∃ r : Γ(M,V.1), tensorSections L M V.1 e r = x := by
  let η : Γ(L,V.1) ⊗[Γ(Y,V.1)] Γ(M,V.1) →ₗ[Γ(Y,V.1)] Γ(L ⊗ M,V.1) :=
    ((tensorSectionsHom L M).app (Opposite.op V.1)).hom
  obtain ⟨t,ht⟩ := (tensorSectionsHom_app_bijective_of_isAffineOpen L M V.2).surjective x
  have H : ∀ t, ∃ r : Γ(M,V.1), η t = tensorSections L M V.1 e r := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero =>
      refine ⟨0,?_⟩
      change η 0 = η (e ⊗ₜ[Γ(Y,V.1)] (0 : Γ(M,V.1)))
      rw [TensorProduct.tmul_zero]
    | tmul a b =>
      refine ⟨he.coord le_rfl a • b,?_⟩
      change tensorSections L M V.1 a b = tensorSections L M V.1 e (he.coord le_rfl a • b)
      have ha : a = he.coord le_rfl a • e := by
        simpa only [res_self] using (he.coord_smul_frame le_rfl a).symm
      exact (congrArg (fun v => tensorSections L M V.1 v b) ha).trans
        ((tensorSections_smul_left L M V.1 _ e b _ rfl).trans
          (tensorSections_smul_right L M V.1 _ e b _ rfl).symm)
    | add t u h₁ h₂ =>
      obtain ⟨r,hr⟩ := h₁
      obtain ⟨s,hs⟩ := h₂
      exact ⟨r+s,(map_add η t u).trans (by rw [hr,hs,tensorSections_add_right])⟩
  obtain ⟨r,hr⟩ := H t
  exact ⟨r,hr.symm.trans ht⟩

end
end RationalCurves.JetAlgebra
