import RationalCurves.RelativeEvaluation
import RationalCurves.IsomorphismOnBasis

/-! Identify the pushforward on the whole base. The section map
is the adjoint of the canonical evaluation of the graded piece. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open RationalCurves.ProjectiveSections
universe u
namespace RationalCurves.Ambient
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000
set_option maxRecDepth 3400

variable {C : Scheme.{u}} [IsIntegral C] (L : C.Modules) [L.IsLineBundle]
  (k r m : ℕ) [NeZero r] (hk : 2 ≤ k) (hd : k.factorial ∣ m) (hm : 0 < m)

include hk hd hm in
theorem comparison_iso :
    IsIso (ProjectiveSections.compare (algebra L k r) m) := by
  apply BasisIso.local_iso _ (fun A => IsAffineOpen A ∧ Nonempty A ∧
    ∃ x : Γ(L,A), IsFrame L A x)
  · intro U p hp
    obtain ⟨A,ha,hu,hp',x,hx⟩ := exists_affine_frame_le L hp
    exact ⟨A,hp',hu,ha,⟨p,hp'⟩,x,hx⟩
  · rintro A ⟨ha,hn,x,h⟩
    exact compare_bijective (algebra L k r) m ⟨A,ha⟩
      (twist_bijective k r hk h le_rfl ha hd hm)

def piece_direct (hk : 2 ≤ k) (hd : k.factorial ∣ m) (hm : 0 < m) :
    (algebra L k r).part m ≅ (pushforward (space L k r).hom).obj (twist L k r m) :=
  have := comparison_iso L k r m hk hd hm
  asIso (ProjectiveSections.compare (algebra L k r) m)

end
end RationalCurves.Ambient
