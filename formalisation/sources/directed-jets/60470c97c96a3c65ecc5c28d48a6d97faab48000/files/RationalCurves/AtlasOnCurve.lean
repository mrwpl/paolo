import RationalCurves.PolynomialReframing

/-! A weighted polynomial atlas of the ambient relative Proj with the
specified dual coordinates. We lift the indices only for the relative
Proj library, whose variables and ground ring share a universe. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.Ambient
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

variable {C : Scheme.{u}} (L : C.Modules) [L.IsLineBundle] (k r : ℕ)

abbrev Vars (k r : ℕ) := ULift.{u} (Fin k × Fin r)
def weights : Vars.{u} k r → ℕ := fun i => i.down.1.val + 1

theorem positive (i : Vars.{u} k r) : 0 < weights k r i := Nat.succ_pos _

structure Open (L : C.Modules) where
  site : C.AffineZariskiSite
  generator : Γ(L,site.toOpens)
  frame : IsFrame L site.toOpens generator

theorem frame_cover (p : C) : ∃ i : Open L, p ∈ i.site.toOpens := by
  obtain ⟨U,ha,_,hx,x,h⟩ := exists_affine_frame_le L (p := p) (U := ⊤) (by simp)
  exact ⟨⟨⟨U,ha⟩,x,h⟩,hx⟩

def atlas : (algebra L k r).toGradedAffineAlgebra.WeightedPolynomialAtlas (weights k r) where
  I := Open L
  chart i := i.site
  covers := frame_cover L
  equiv i := (localPoly k r i.frame le_rfl i.site.2).trans
    (MvPolynomial.renameEquiv _ Equiv.ulift.symm).toRingEquiv
  equiv_grading i m a := by
    let e : (Fin k × Fin r) ≃ Vars.{u} k r := Equiv.ulift.symm
    refine (local_weight k r i.frame le_rfl i.site.2 m a).trans ?_
    change _ ↔ MvPolynomial.IsWeightedHomogeneous (weights k r)
      (MvPolynomial.rename e (localPoly k r i.frame le_rfl i.site.2 a)) m
    constructor
    · exact fun h => h.rename_of e.injective (fun _ => rfl)
    · intro h
      have h' := h.rename_of e.symm.injective (w' := Jets.wt) (fun _ => rfl)
      rwa [MvPolynomial.rename_rename, Equiv.symm_comp_self, MvPolynomial.rename_id] at h'
  equiv_unit i t := by
    change MvPolynomial.rename (Equiv.ulift.symm : _ ≃ Vars.{u} k r)
      (localPoly k r i.frame le_rfl i.site.2 ((algebra L k r).sectionsUnitHom i.site.toOpens t)) = _
    rw [local_scalar,MvPolynomial.rename_C]


end
end RationalCurves.Ambient
