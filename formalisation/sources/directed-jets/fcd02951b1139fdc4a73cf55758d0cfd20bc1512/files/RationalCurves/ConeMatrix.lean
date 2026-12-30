import RationalCurves.ConeChanges
import RationalCurves.ParameterFrame

/-! Identify the common linear part on every overlap and place the
actual changes in the triangular form of the manuscript. -/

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

open Matrix Module

def matrix : GL (Fin (r+1)) Γ(Y,A) :=
  ⟨Q.patch.c.directionChange P.patch.c l b a, P.patch.c.directionChange Q.patch.c l a b,
    Basis.toMatrix_mul_toMatrix_flip _ _, Basis.toMatrix_mul_toMatrix_flip _ _⟩

variable [SmoothOfRelativeDimension n (overField K X)]

theorem linear (hc : CharZero K ∨ IsIso i) (q : Fin k) (v j : Fin (r+1)) :
    linearAt (q,v) (P.change Q l a b (MvPolynomial.X (q,j))) =
      ((P.matrix Q l a b)⁻¹).val j v := by
  have : V.IsQuasicoherent := IsCoherent.quasicoherent
  have := relative_smooth d.equations n
  have := SmoothOfRelativeDimension.smooth (n+1) (π₁ d.equations)
  obtain ⟨x,hx⟩ := P.inhabited
  obtain ⟨y,hy⟩ := Q.inhabited
  refine (P.change_spec Q l a b).linear Q.generates P.graded Q.graded q v
    (fun t => ((P.matrix Q l a b)⁻¹).val t v) (fun z => ?_) j
  simp only [tuple,P.patch.taylor_linear hc hx P.universal,
    Q.patch.taylor_linear hc hy Q.universal]
  have h : A ≤ l ⁻¹ᵁ (P.patch.c.base ⊓ Q.patch.c.base) := le_inf a b
  exact P.patch.jacobian_change Q.patch inf_le_left inf_le_right l h z v

theorem nonlinear [NeZero k] (hc : CharZero K ∨ IsIso i) :
    ∃ Φ : (Weights.jet k).Correction (r+1) Γ(Y,A),
      P.change Q l a b =
        MvPolynomial.aeval ((Weights.jet k).corrected (P.matrix Q l a b) Φ) :=
  Jets.correction _ (P.change_graded Q l a b) _ (P.linear Q l a b hc)

end Data.Param
end Cone
end
end RationalCurves
