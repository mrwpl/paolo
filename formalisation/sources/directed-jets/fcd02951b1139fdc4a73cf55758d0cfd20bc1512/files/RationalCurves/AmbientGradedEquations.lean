import RationalCurves.AmbientGradedSheaf
import RationalCurves.DirectedEquations

/-! The graded equations on the actual Proj chart, compared with
restriction of the global tensor sheaf to directed jets. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.Cone.Data
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3400
open Jets
attribute [local instance] MvPolynomial.weightedGradedAlgebra

variable {K : Type u} [Field K] {X C : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] (d : Data i) (f : C ⟶ X)

variable (n : ℕ) [SmoothOfRelativeDimension n (overField K X)]
    (hc : CharZero K ∨ IsIso i) (r k : ℕ) [NeZero k]
    (hl : ∀ x : C, f x ∈ Pfaffian.splitOpen i r) (m : ℕ)

def toDirected :
    (Ambient.algebra (d.curveLine f) k (d.N+1)).part m ⟶ d.directed n hc r k f hl m :=
  (Ambient.tensorIso (d.curveLine f) k (d.N+1) m).inv ≫ d.fromAmbient n hc r k f hl m

theorem toDirected_epi : Epi (d.toDirected f n hc r k hl m) := by
  have := d.fromAmbient_epi n hc r k f hl m
  unfold toDirected
  infer_instance

theorem kernel_cut (Q : d.Plot f n r k)
    (s : Γ((Ambient.algebra (d.curveLine f) k (d.N+1)).part m,Q.site.toOpens)) :
    (d.toDirected f n hc r k hl m).app Q.site.toOpens s = 0 ↔
      Q.cut ((Ambient.algebra (d.curveLine f) k (d.N+1)).ofPiece Q.site.toOpens m s) = 0 := by
  let e := Ambient.tensorIso (d.curveLine f) k (d.N+1) m
  let v := e.inv.app Q.site.toOpens s
  change (d.fromAmbient n hc r k f hl m).app Q.site.toOpens v = 0 ↔ _
  rw [d.kernel_on n hc r k f hl m Q.param Q.inside v,Q.equations]
  have he := Ambient.tensorIso_coordinates k (d.N+1) m (Q.param.frame f)
    Q.inside Q.site.2 v
  have hv : e.hom.app Q.site.toOpens v = s := by
    change (e.inv ≫ e.hom).app Q.site.toOpens s = s
    rw [e.inv_hom_id]
    rfl
  rw [← he]
  exact iff_of_eq (congrArg (fun z => Q.ambient
    ((Ambient.algebra (d.curveLine f) k (d.N+1)).ofPiece Q.site.toOpens m z) ∈
      (Q.param.patch.family.base (Q.param.coeffs f Q.inside)).ideal k) hv)

end
end RationalCurves.Cone.Data
