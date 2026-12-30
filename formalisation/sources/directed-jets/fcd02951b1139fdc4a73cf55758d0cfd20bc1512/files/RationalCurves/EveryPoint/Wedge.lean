import RationalCurves.EveryPoint.FieldVertical
import RationalCurves.EveryPoint.OmegaOpen

/-! Evaluation of the two-form h*ω ∧ d(p*z) on arbitrary pairs
of derivations of the surface function field. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Intersection
open scoped AlgebraicGeometry
universe u
namespace RationalCurves
open Cone
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4600

namespace EveryPoint
variable {K L F : Type u} [Field K] [Field L] [Field F] [Algebra K L] [Algebra K F]
    [IsAlgClosed K] [CharZero K]
    {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))] {U : X.Opens}
    {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}

theorem vertical_wedge (l : L →+* F) (hl : l.comp (algebraMap K L) = algebraMap K F)
    (ht : Algebra.trdeg K L = 1) (z : L) (hn : ∀ c, z ≠ algebraMap K L c)
    (g : Γ(X,U) →+* F)
    (H : ∀ D : Derivation K F F, (∀ b, D (l b) = 0) → Kills i g D)
    (D E : Derivation K F F)
    (a b : Γ(Omega (overField K X),U) →ₛₗ[g] F)
    (ha : Eval g D a) (hb : Eval g E b)
    (w : Γ(Omega (overField K X),U)) (hw : (Pfaffian.transpose i).app U w = 0) :
    E (l z) * a w = D (l z) * b w := by
  let d := E (l z) • D - D (l z) • E
  let c := E (l z) • a - D (l z) • b
  have hz : d (l z) = 0 := by
    change E (l z) * D (l z) - D (l z) * E (l z) = 0
    exact sub_eq_zero.mpr (mul_comm ..)
  have hc : Eval g d c := by
    intro x
    change E (l z) * a (Tangent.d _ x) - D (l z) * b (Tangent.d _ x) =
      E (l z) * D (g x) - D (l z) * E (g x)
    rw [ha,hb]
  exact sub_eq_zero.mp (H d (vertical_of_parameter l hl d ht z hn hz) c hc w hw)

end EveryPoint
end
end RationalCurves
