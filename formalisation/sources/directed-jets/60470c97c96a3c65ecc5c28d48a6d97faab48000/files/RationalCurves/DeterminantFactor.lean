import RationalCurves.ConeMatrix
import RationalCurves.ParameterCocycle

/-! On each overlap the determinant is the power of the inverse
determinant of the lifted frame. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u v
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3200

namespace Cone
open EtaleChart
open MiyaokaMori.DualPullback
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] (d : Data i) {r n : ℕ}

open Jets

namespace Data.Param
variable {d} {k : ℕ} (P Q : d.Param n r k) {Y : Scheme.{u}} (l : Y ⟶ X)
    {A : Y.Opens} (a : A ≤ l ⁻¹ᵁ P.patch.c.base) (b : A ≤ l ⁻¹ᵁ Q.patch.c.base)

variable [NeZero k] (m : ℕ)

def onWeight : Module.End Γ(Y,A) ((Weights.jet k).space Γ(Y,A) (r+1) m) :=
  (P.change Q l a b).toLinearMap.restrict fun _ hp =>
    (P.change_graded Q l a b).image hp

theorem onWeight_apply (p : (Weights.jet k).space Γ(Y,A) (r+1) m) :
    (P.onWeight Q l a b m p).val = P.change Q l a b p.val := rfl

theorem factor_det [SmoothOfRelativeDimension n (overField K X)] (hc : CharZero K ∨ IsIso i) :
    LinearMap.det (P.onWeight Q l a b m) =
      (P.patch.c.directionChange Q.patch.c l a b).det ^ (Weights.jet k).exponent (r+1) m := by
  obtain ⟨Φ,hΦ⟩ := P.nonlinear Q l a b hc
  have eq : P.onWeight Q l a b m = (Weights.jet k).correctedPull m (P.matrix Q l a b) Φ := by
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    rw [onWeight_apply,hΦ]
    rfl
  rw [eq,Weights.nonlinear_determinant,zpow_neg,zpow_natCast,← inv_pow]
  rfl

end Data.Param
end Cone
end
end RationalCurves
