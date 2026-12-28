import RationalCurves.PullNegative
import RationalCurves.ExteriorEpi

/-! Determinant map of an actual quotient on a big open. The
specification retains the chosen identification on the open. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.Wedge
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {X Y : Scheme.{u}} {B L : X.Modules} (l : Y ⟶ X) {D : Y.Modules}
  (p : (Scheme.Modules.pullback l).obj B ⟶ D) (s : ℕ)
  (a : moduleExteriorPower Y D s ≅ (Scheme.Modules.pullback l).obj L)

def quotient : (Scheme.Modules.pullback l).obj (moduleExteriorPower X B s) ⟶
    (Scheme.Modules.pullback l).obj L :=
  (moduleExteriorPullbackIso l B s).hom ≫ moduleExteriorMap Y s p ≫ a.hom

theorem quotient_epi [Epi p] : Epi (quotient l p s a) := by
  have := epi s p
  unfold quotient
  infer_instance

variable [IsIntegral X] [IsLocallyNoetherian X] [X.IsRegular]
    (U : X.Opens) (hU : Hartogs.Big U)
    {R : U.toScheme.Modules}
    (π : (Scheme.Modules.pullback U.ι).obj B ⟶ R)
    (d : moduleExteriorPower U.toScheme R s ≅ (Scheme.Modules.pullback U.ι).obj L)

include hU in
theorem extends_map [L.IsLineBundle] :
    ∃! φ : moduleExteriorPower X B s ⟶ L,
      (Scheme.Modules.pullback U.ι).map φ = quotient U.ι π s d :=
  Hartogs.extend (Reflexive.factorial X) hU L _

end
end RationalCurves.Wedge
