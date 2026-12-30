import RationalCurves.FrameTransport

/-! The map of a tuple to the total space is natural in the base
and in the test ring. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u v
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3200

namespace Cone
open MiyaokaMori.DualPullback
open CategoryTheory.Limits
variable {X Y W : Scheme.{u}} (L : X.Modules) [L.IsLineBundle]
  {U : X.Opens} {V : W.Opens} {e : Γ(L,U)}

open AffinePoint
variable (h : IsAffineOpen U) (v : Γ(L,U)) {R : Type u} [CommRing R] {N : ℕ}
  (α : Γ(X,U) →+* R) (x : Fin (N+1) → R)

theorem vector_pull {g : W ⟶ X} (f : space R ⟶ W) (hf : f ≫ g = point h α)
    (m : Over.mk g ⟶ tot L N) (hu : V ≤ g ⁻¹ᵁ U) (a : ⊤ ≤ f ⁻¹ᵁ V)
    (w : Fin (N+1) → Γ(W,V))
    (hw : ∀ j, ((Scheme.Modules.pullback g).obj L).res le_top (entry L g m j) =
      w j • pullbackSectionsOn g L U V hu v)
    (hx : ∀ j, (f.appLE V ⊤ a).hom (w j) = toGlobal (x j)) :
    f ≫ m.left = (vector L h v α x).left := by
  let m' : Over.mk (point h α) ⟶ tot L N :=
    Over.homMk (f ≫ m.left) (by rw [Category.assoc,Over.w]; exact hf)
  have eq : m' = vector L h v α x := by
    apply entry_ext
    intro j
    exact (entry_base_change L _ f hf m m' rfl hu a (lands h α) j (w j) (hw j)).trans (by
      rw [hx,vector_entry])
  exact congrArg (fun t => t.left) eq

theorem vector_change {A : Type u} [CommRing A] (β : R →+* A) :
    Spec.map (CommRingCat.ofHom β) ≫ (vector L h v α x).left =
      (vector L h v (β.comp α) (β ∘ x)).left := by
  refine vector_pull L h v _ _ _ (change_ring h α β) _ (lands h α) (le_refl ⊤)
    (fun j => toGlobal (x j)) (fun j => ?_) (fun j => ?_)
  · rw [res_self,vector_entry]
  · have he : (Spec.map (CommRingCat.ofHom β)).appLE ⊤ ⊤ le_rfl =
        (Spec.map (CommRingCat.ofHom β)).appTop :=
      ((Spec.map (CommRingCat.ofHom β)).app_eq_appLE (U := ⊤)).symm
    rw [he]
    exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom β)) (x j)).symm

end Cone
end
end RationalCurves
