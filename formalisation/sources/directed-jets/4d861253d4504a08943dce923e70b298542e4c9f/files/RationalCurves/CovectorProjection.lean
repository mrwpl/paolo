import RationalCurves.AnnihilatorTransfer
import RationalCurves.CoordinateDualSections

/-! A projector onto the forms killing the subbundle. The same test
can now be made using velocities over arbitrary coefficient rings. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u v
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3200

namespace Pfaffian
variable {X : Scheme.{u}} {V T : X.Modules} {i : V ⟶ dualSheaf T}
  {r : ℕ} {U : X.Opens} (c : SplitFrame i U r)

def SplitFrame.residual : Γ(T,U) →ₗ[Γ(X,U)] Γ(T,U) :=
  LinearMap.id - ∑ a, (dualPair (i.app U (c.fields.basis U le_rfl a)) le_rfl).smulRight (c.coframe a)

theorem SplitFrame.residual_eq (ω : Γ(T,U)) :
    c.residual ω = ω - c.lift le_rfl ((transpose i).app U ω) := by
  have h (v : Γ(V,U)) : dualPair ((transpose i).app U ω) le_rfl v =
      dualPair (i.app U v) le_rfl ω := by
    change dualPair (i.app U v) le_rfl (T.res le_rfl ω) = _
    rw [T.res_self]
  simp only [residual,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.sum_apply,
    LinearMap.smulRight_apply,lift,h,T.res_self]

theorem SplitFrame.residual_zero (ω : Γ(T,U)) :
    (transpose i).app U (c.residual ω) = 0 := by
  rw [c.residual_eq,map_sub,c.lift_spec,sub_self]

theorem SplitFrame.residual_fixed (ω : Γ(T,U)) :
    c.residual ω = ω ↔ (transpose i).app U ω = 0 := by
  constructor
  · intro h
    exact h ▸ c.residual_zero ω
  · intro h
    rw [c.residual_eq,h]
    have h0 (v : Γ(V,U)) : dualPair (0 : Γ(dualSheaf V,U)) le_rfl v = 0 := rfl
    simp [lift,h0]

theorem at_self (ω : Γ(T,U)) (h : (transpose i).app U ω = 0) (v : Γ(V,U)) :
    dualPair (i.app U v) le_rfl ω = 0 := by
  simpa only [T.res_self] using (transpose_zero_iff i ω).mp h U le_rfl v

end Pfaffian

namespace EtaleChart.Coordinates
variable {X S : Scheme.{u}} {p : X ⟶ S} {s : S ⟶ X} {V : X.Modules}
  {n r : ℕ} {i : V ⟶ dualSheaf (Omega p)} (c : Coordinates p s i n r)
  {R : Type v} [CommRing R] {α : Γ(X,c.domain) →+* R}
  (z : Γ(Omega p,c.domain) →ₛₗ[α] R)

theorem kills : c.Directed z ↔ ∀ ω, (∀ v, dualPair (i.app c.domain v) le_rfl ω = 0) →
    z ω = 0 := by
  constructor
  · rintro ⟨v,h⟩ ω hω
    rw [h]
    exact Finset.sum_eq_zero fun a _ => by
      change α (dualPair (i.app c.domain _) le_rfl ω) * v a = 0
      rw [hω,map_zero,zero_mul]
  · intro h
    refine ⟨fun a => z (c.vectors.coframe a),fun ω => ?_⟩
    have e := h _ (Pfaffian.at_self _ (c.vectors.residual_zero ω))
    simp only [Pfaffian.SplitFrame.residual, LinearMap.sub_apply,LinearMap.id_apply,
      LinearMap.sum_apply, LinearMap.smulRight_apply, map_sub, map_sum, map_smulₛₗ,
      smul_eq_mul,sub_eq_zero] at e
    exact e

end EtaleChart.Coordinates
end
end RationalCurves
