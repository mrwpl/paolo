import RationalCurves.PushAmbient

/-! A map from a line bundle that hits a frame locally
is invertible. Use the sheaf map itself on all subopens. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules Opposite
universe u
namespace RationalCurves.OnChart
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000
set_option maxRecDepth 3300

variable {X Y Z J : Scheme.{u}} {M N : X.Modules}

theorem frame_bijective (φ : M ⟶ N) {U : X.Opens} {x y : Γ(M,U)}
    (h : IsFrame M U x) (g : IsFrame N U (φ.app U y)) :
    Function.Bijective (φ.app U).hom := by
  have hu := h U le_rfl
  have hv := g U le_rfl
  rw [res_self] at hu hv
  constructor
  · intro s t e
    obtain ⟨a,rfl⟩ := hu.2 s
    obtain ⟨b,rfl⟩ := hu.2 t
    obtain ⟨c,hc⟩ := hu.2 y
    change a • x = b • x
    suffices a = b by rw [this]
    apply hv.1
    change a • φ.app U y = b • φ.app U y
    change c • x = y at hc
    change φ.app U (a • x) = φ.app U (b • x) at e
    rw [Hom.app_smul,Hom.app_smul] at e
    rw [← hc,Hom.app_smul,smul_comm a,smul_comm b,e]
  · intro s
    obtain ⟨a,ha⟩ := hv.2 s
    exact ⟨a • y,(Hom.app_smul φ a y).trans ha⟩

theorem invert [M.IsLineBundle] (φ : M ⟶ N)
    (h : ∀ p : X, ∃ U : X.Opens, p ∈ U ∧ ∃ t : Γ(M,U), IsFrame N U (φ.app U t)) :
    IsIso φ := by
  apply BasisIso.local_iso _ (fun U => ∃ x y : Γ(M,U), IsFrame M U x ∧ IsFrame N U (φ.app U y))
  · intro A p hp
    obtain ⟨V,hv,t,ht⟩ := h p
    obtain ⟨W,hw,hw',u,hu⟩ := exists_frame_le M (show p ∈ A ⊓ V from ⟨hp,hv⟩)
    have i : W ≤ V := hw.trans inf_le_right
    refine ⟨W,hw',hw.trans inf_le_left,u,M.res i t,hu,?_⟩
    rw [Pfaffian.res_apply]
    exact ht.restrict i
  · rintro U ⟨x,y,hx,hy⟩
    exact frame_bijective φ hx hy

end
end RationalCurves.OnChart
