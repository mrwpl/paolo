import RationalCurves.AmbientTransitions

/-! On every subopen, the kernel is exactly the weight part of the
coefficient ideal. The quotient map is the actual sheaf morphism. -/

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
  [V.IsCoherent] [Mono i] (d : Data i)

open Jets

namespace Data
variable (n : ℕ) [SmoothOfRelativeDimension n (overField K X)]
    (hc : CharZero K ∨ IsIso i) (r k : ℕ) [NeZero k] {Y : Scheme.{u}} (l : Y ⟶ X)
    (hl : ∀ y : Y, l y ∈ Pfaffian.splitOpen i r)

variable (m : ℕ)

variable (P : d.Param n r k) {A : Y.Opens} (a : A ≤ l ⁻¹ᵁ P.patch.c.base)

def equationQuotient : (P.patch.family.base (P.coeffs l a)).functions k m ≃ₗ[Γ(Y,A)]
    Γ(d.directed n hc r k l hl m,A) :=
  (((P.patch.is_chart P.universal).base (P.coeffs l a)).pieceEquiv
    (induced_graded P.graded (P.coeffs l a)) m).trans ((d.cocycle n hc r k l hl m).realize P a)

theorem restrict_on (p : Piece k (Fin (d.N+1)) Γ(Y,A) m) :
    (d.restrictJets n hc r k l hl m).app A
      ((d.ambientSystem n hc r k l hl m).realize P a p) =
        d.equationQuotient n hc r k l hl m P a
          (((P.patch.family.base (P.coeffs l a)).relations k m).mkQ p) :=
  (d.quotientArrow n hc r k l hl m).on_realize P a p

theorem restrict_zero (p : Piece k (Fin (d.N+1)) Γ(Y,A) m) :
    (d.restrictJets n hc r k l hl m).app A
      ((d.ambientSystem n hc r k l hl m).realize P a p) = 0 ↔
        p.val ∈ (P.patch.family.base (P.coeffs l a)).ideal k := by
  rw [d.restrict_on, map_eq_zero_iff _ (d.equationQuotient n hc r k l hl m P a).injective]
  exact Submodule.Quotient.mk_eq_zero _

end Data
end Cone
end
end RationalCurves
