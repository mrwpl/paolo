import RationalCurves.BlockCoefficients
import RationalCurves.RelativeEvaluation

/-! Evaluate an ordered tensor coordinate as a section of the
relative Proj twist over a framed open. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory AlgebraicGeometry
universe u
namespace RationalCurves.Ambient
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 3700

namespace Block
variable {C : Scheme.{u}} {L : C.Modules} [L.IsLineBundle] {k r : ℕ}
  {U V A B : C.Opens} {x : Γ(L,U)} {y : Γ(L,V)}
  (h : IsFrame L U x) (a : A ≤ U)
  (q : Fin k) (I : Fin (size q) → Fin r)

def value :
    Γ(twist L k r k.factorial,(space L k r).hom ⁻¹ᵁ A) :=
  (ProjectiveSections.compare (algebra L k r) k.factorial).app A (coeff h a q I)

theorem value_res (t : B ≤ A) :
    (twist L k r k.factorial).res (show (space L k r).hom ⁻¹ᵁ B ≤ _ from fun _ hz => t hz) (value h a q I) =
      value h (t.trans a) q I := by
  have e := Pfaffian.res_apply (ProjectiveSections.compare (algebra L k r) k.factorial)
    t (coeff h a q I)
  rw [coeff_res] at e
  exact e.symm

theorem value_change (g : IsFrame L V y) (b : A ≤ V) (z : Γ(C,A))
    (e : L.res a x = z • L.res b y) :
    value g b q I = ((space L k r).hom.app A).hom (z ^ size q) • value h a q I := by
  unfold value
  rw [coeff_change h a q I g b z e,Hom.app_smul]
  rfl

end Block
end
end RationalCurves.Ambient
