import RationalCurves.KernelCoherence
import MiyaokaMori.AlgebraicGeometry.Modules.Basic.BiproductSections

/-! On every affine subopen of a frame open, generation by a sum of
copies of a line bundle gives generation on sections by the chosen frame. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.Pfaffian
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {X : Scheme.{u}} {L G M Q : X.Modules} {t : ℕ} {A U : X.Opens}

theorem affine_generation [L.IsLineBundle] [G.IsQuasicoherent]
    (φ : Fin t → (L ⟶ G)) (hφ : Epi (biproduct.desc φ))
    (hA : IsAffineOpen A) (h : A ≤ U) {f : Γ(L,U)} (hf : IsFrame L U f)
    (s : Γ(G,A)) :
    ∃ c : Fin t → Γ(X,A), ∑ a, c a • G.res h ((φ a).app U f) = s := by
  let E := fun _ : Fin t => L
  have : (⨁ E).IsLocallyFree := by unfold E; infer_instance
  have : (⨁ E).IsQuasicoherent := isQuasicoherent_of_isLocallyFree _
  obtain ⟨x,hx⟩ := Stacks01y1Aux.surjective_app_of_epi (biproduct.desc φ) hA s
  choose c hc using fun a => (hf A h).surjective ((biproduct.π E a).app A x)
  refine ⟨c,?_⟩
  refine Eq.trans ?_ hx
  conv_rhs => rw [biproduct_sections_total E A x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, biproduct.ι_desc,
    ← hc a, Scheme.Modules.Hom.app_smul, res_apply]

theorem affine_kernel [L.IsLineBundle] (p : M ⟶ Q) [(kernel p).IsQuasicoherent]
    (φ : Fin t → (L ⟶ kernel p)) (hφ : Epi (biproduct.desc φ))
    (hA : IsAffineOpen A) (h : A ≤ U) {f : Γ(L,U)} (hf : IsFrame L U f)
    (w : Γ(M,A)) :
    p.app A w = 0 ↔ ∃ c : Fin t → Γ(X,A),
      ∑ a, c a • M.res h ((φ a ≫ kernel.ι p).app U f) = w := by
  constructor
  · intro h0
    obtain ⟨s,hs⟩ := sections_kernel_exists p A w h0
    obtain ⟨c,hc⟩ := affine_generation φ hφ hA h hf s
    refine ⟨c, ?_⟩
    rw [← hs, ← hc, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Scheme.Modules.Hom.app_smul, res_apply]
    rfl
  · rintro ⟨c,rfl⟩
    rw [map_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Scheme.Modules.Hom.app_smul, res_apply, ← ConcreteCategory.comp_apply,
      ← Scheme.Modules.Hom.comp_app, Category.assoc, kernel.condition, comp_zero]
    change c a • sectionRes Q h 0 = 0
    rw [map_zero, smul_zero]

end
end RationalCurves.Pfaffian
