import MiyaokaMori.AlgebraicGeometry.Modules.LocallyFree.Frame
import MiyaokaMori.AlgebraicGeometry.Modules.Flat.TorsionFreeSheaf
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-! A line bundle on an integral scheme has torsion-free direct
image under a quasi-compact dominant morphism of integral schemes.
No flatness of the morphism is used. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules TopologicalSpace
universe u
namespace RationalCurves.DirectImage
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 2400

variable {X Y : Scheme.{u}}

theorem line_cancel [IsIntegral X] (L : X.Modules) [L.IsLineBundle]
    {U : X.Opens} (a : Γ(X,U)) (ha : a ≠ 0) (s : Γ(L,U)) (hs : a • s = 0) : s = 0 := by
  choose W hW hx v hv using fun x : U => exists_frame_le L x.property
  let Q : TopCat.Sheaf Ab X := ⟨_,L.isSheaf⟩
  have hc : U ≤ iSup W := fun x y => Opens.mem_iSup.mpr ⟨⟨x,y⟩,hx ⟨x,y⟩⟩
  refine Q.eq_of_locally_eq' W U (fun x => homOfLE (hW x)) hc s 0 (fun x => ?_)
  letI : Nonempty (W x) := ⟨x.val,hx x⟩
  let g := X.presheaf.map (homOfLE (hW x)).op
  have hn : g a ≠ 0 := fun h => ha
    (map_injective_of_isIntegral X (homOfLE (hW x)) (h.trans (map_zero g.hom).symm))
  have hr := congrArg (L.res (hW x)) hs
  rw [L.res_smul] at hr
  have ez : L.res (hW x) 0 = 0 := map_zero (L.presheaf.map (homOfLE (hW x)).op).hom
  rw [ez] at hr
  let e := (hv x).coordEquiv le_rfl
  have eq := congrArg e hr
  rw [e.map_smul,map_zero,smul_eq_mul] at eq
  change L.res (hW x) s = L.res (hW x) 0
  rw [ez]
  exact e.injective (((mul_eq_zero.mp eq).resolve_left hn).trans (map_zero e).symm)

theorem no_torsion (N : Y.Modules)
    (h : ∀ (U : Y.Opens) (a : Γ(Y,U)) (s : Γ(N,U)), a • s = 0 → a = 0 ∨ s = 0) :
    N.IsTorsionFree := by
  intro x
  letI := moduleStalkModule Y N x
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro a s
  obtain ⟨U,hx,r,rfl⟩ := Y.presheaf.exists_germ_eq a
  obtain ⟨V,hv,hy,t,rfl⟩ := N.presheaf.exists_le_germ_eq s hx
  rw [← Y.presheaf.germ_res_apply (homOfLE hv) x hy r]
  let b : Γ(Y,V) := Y.presheaf.map (homOfLE hv).op r
  have hs : N.presheaf.germ V x hy (b • t) =
      Y.presheaf.germ V x hy b • N.presheaf.germ V x hy t :=
    PresheafOfModules.germ_smul (R := Y.presheaf) N.val x V hy b t
  intro he
  obtain ⟨W,hxW,j,_,hW⟩ := N.presheaf.germ_eq x hy hy (b • t) 0
    (hs.trans (he.trans (map_zero (N.presheaf.germ V x hy).hom).symm))
  rw [map_zero] at hW
  change N.res (leOfHom j) (b • t) = 0 at hW
  rw [N.res_smul] at hW
  rcases h W _ _ hW with h0|h0
  · left
    change Y.presheaf.germ V x hy b = 0
    rw [← Y.presheaf.germ_res_apply (homOfLE (leOfHom j)) x hxW b,h0,map_zero]
  · right
    rw [← N.presheaf.germ_res_apply j x hxW t]
    change N.presheaf.germ W x hxW (N.res (leOfHom j) t) = 0
    rw [h0,map_zero]

theorem line_push [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y)
    [QuasiCompact f] [IsDominant f] (L : X.Modules) [L.IsLineBundle] :
    ((pushforward f).obj L).IsTorsionFree := by
  letI := IsSchemeTheoreticallyDominant.of_isDominant f
  apply no_torsion
  intro U a s h
  by_cases ha : a = 0
  · exact Or.inl ha
  right
  exact line_cancel L (f.app U a)
    (fun e => ha (f.app_injective U (e.trans (map_zero (f.app U).hom).symm))) s h

end
end RationalCurves.DirectImage
