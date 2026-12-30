import RationalCurves.CoordinatePullback
import RationalCurves.ConeInverse

/-! Points of the total space of the sum are tuples, with compatibility
under base change even when the frame only exists on a small open.
The direct sum computation adapts ConeInverse.Inverse.toTot_coord. -/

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

open Opposite

abbrev tot (N : ℕ) := Scheme.totalSpace (Scheme.Modules.pow L (N+1))
variable {N : ℕ} (b : Y ⟶ X)

def entry (m : Over.mk b ⟶ tot L N) (i : Fin (N+1)) :
    Γ((Scheme.Modules.pullback b).obj L,⊤) :=
  (((Scheme.Modules.pullback b).map (biproduct.π (fun _ : Fin (N+1) => L) i)).val.app
    (op ⊤)).hom (Scheme.totalSpaceHomEquiv (Scheme.Modules.pow L (N+1)) (Over.mk b) m)

def pointOf (y : Fin (N+1) → Γ((Scheme.Modules.pullback b).obj L,⊤)) :
    Over.mk b ⟶ tot L N :=
  (Scheme.totalSpaceHomEquiv (Scheme.Modules.pow L (N+1)) (Over.mk b)).symm
    (∑ j, (((Scheme.Modules.pullback b).map (biproduct.ι
      (fun _ : Fin (N+1) => L) j)).val.app (op ⊤)).hom (y j))

theorem entry_pointOf (y : Fin (N+1) → Γ((Scheme.Modules.pullback b).obj L,⊤))
    (i : Fin (N+1)) : entry L b (pointOf L b y) i = y i := by
  unfold entry pointOf
  rw [Equiv.apply_symm_apply]
  rw [map_sum, Finset.sum_eq_single i]
  · have h : (Scheme.Modules.pullback b).map
          (biproduct.ι (fun _ : Fin (N + 1) => L) i) ≫
        (Scheme.Modules.pullback b).map
          (biproduct.π (fun _ : Fin (N + 1) => L) i) = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, biproduct.ι_π_self,
        CategoryTheory.Functor.map_id]
    exact congrArg (fun φ : (Scheme.Modules.pullback b).obj L ⟶
      (Scheme.Modules.pullback b).obj L =>
      (φ.val.app (op ⊤)).hom (y i)) h
  · intro j _ hj
    have h : (Scheme.Modules.pullback b).map
          (biproduct.ι (fun _ : Fin (N + 1) => L) j) ≫
        (Scheme.Modules.pullback b).map
          (biproduct.π (fun _ : Fin (N + 1) => L) i) = 0 := by
      rw [← CategoryTheory.Functor.map_comp, biproduct.ι_π_ne _ hj,
        CategoryTheory.Functor.map_zero]
    exact (congrArg (fun φ : (Scheme.Modules.pullback b).obj L ⟶
      (Scheme.Modules.pullback b).obj L =>
      (φ.val.app (op ⊤)).hom (y j)) h).trans rfl
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem entry_ext {p q : Over.mk b ⟶ tot L N}
    (h : ∀ j, entry L b p j = entry L b q j) : p = q :=
  Scheme.totalSpaceHom_ext_of_coordinates (fun _ : Fin (N+1) => L) (Over.mk b) p q h

theorem entry_base_change {g : W ⟶ X} (f : Y ⟶ W) (hf : f ≫ g = b)
    (m : Over.mk g ⟶ tot L N) (m' : Over.mk b ⟶ tot L N) (hm : f ≫ m.left = m'.left)
    (h : V ≤ g ⁻¹ᵁ U) (a : ⊤ ≤ f ⁻¹ᵁ V) (hb : ⊤ ≤ b ⁻¹ᵁ U)
    (j : Fin (N+1)) (r : Γ(W,V))
    (hx : ((Scheme.Modules.pullback g).obj L).res le_top (entry L g m j) =
      r • pullbackSectionsOn g L U V h e) :
    entry L b m' j = (f.appLE V ⊤ a).hom r • pullbackSectionsOn b L U ⊤ hb e :=
  (ConeInverse.Inverse.coordinate_pullback_transport L N g f b hf m m' hm j).symm.trans
    (transport_coeff L f b hf h a hb _ r hx)

end Cone
end
end RationalCurves
