import RationalCurves.SquareTransport

/-! The restriction from the *original* ambient tensor bundle
to directed functions in any regular test family. -/

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules Module
open MiyaokaMori.DualPullback
universe u
namespace RationalCurves.Cone.Data
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3600
open Jets
attribute [local instance] MvPolynomial.weightedGradedAlgebra

variable {K : Type u} [Field K] {X Y C T : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] (d : Data i)
variable (n : ℕ) [SmoothOfRelativeDimension n (overField K X)]
    (hc : CharZero K ∨ IsIso i) (r k : ℕ) [NeZero k] (l : Y ⟶ X)
    (hl : ∀ y : Y, l y ∈ Pfaffian.splitOpen i r) (m : ℕ)

abbrev tensors (k : ℕ) [NeZero k] (m : ℕ) := Ambient.tensors (M d.e) k (d.N+1) m

def projection :
    (Scheme.Modules.pullback l).obj (d.tensors k m) ⟶ d.directed n hc r k l hl m :=
  (Ambient.pullTensors (M d.e) k (d.N+1) m l).hom ≫ d.fromAmbient n hc r k l hl m

theorem projection_epi : Epi (d.projection n hc r k l hl m) :=
  have := d.fromAmbient_epi n hc r k l hl m
  by unfold projection; infer_instance

variable (P : d.Param n r k) {A : Y.Opens} (a : A ≤ l ⁻¹ᵁ P.patch.c.base)

theorem projection_on (s : Γ((Scheme.Modules.pullback l).obj (d.tensors k m),A)) :
    (d.projection n hc r k l hl m).app A s =
      (d.cocycle n hc r k l hl m).realize P a
        (Jets.restriction (induced_graded P.graded (P.coeffs l a)) m
          (Ambient.pulledChart k (d.N+1) m P.patch.frame l a s)) := by
  let y := (Ambient.pullTensors (M d.e) k (d.N+1) m l).hom.app A s
  have e : (d.presentAmbient n hc r k l hl m).hom.app A y =
      (d.ambientSystem n hc r k l hl m).realize P a
        (Ambient.pulledChart k (d.N+1) m P.patch.frame l a s) := by
    refine ((d.presentation n hc r k l hl).compare_on k (d.N+1) m P a y).trans ?_
    apply congrArg ((d.ambientSystem n hc r k l hl m).realize P a)
    unfold y
    rw [Ambient.pullTensors_app k (d.N+1) m P.patch.frame l a]
    exact Ambient.localBase_coordinates k (d.N+1) m P.patch.frame l a s
  change (d.restrictJets n hc r k l hl m).app A
    ((d.presentAmbient n hc r k l hl m).hom.app A y) = _
  rw [e]
  exact (d.quotientArrow n hc r k l hl m).on_realize P a _

end
end RationalCurves.Cone.Data
