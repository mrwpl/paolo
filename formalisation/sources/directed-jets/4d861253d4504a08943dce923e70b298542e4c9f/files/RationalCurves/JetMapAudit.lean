import RationalCurves.JetsOverCurve

/-! Expanded test of the pullback of the original jet quotient.
The base need not itself lie in the regular locus. -/

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules Module
open MiyaokaMori.DualPullback
universe u
namespace RationalCurves
open Cone Cone.Data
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


variable (P : d.Param n r k) (f : C ⟶ X) (j : T ⟶ C) (g : T ⟶ Y)
  (e : j ≫ f = g ≫ l)
  [IsOpenImmersion j]


include e in
theorem pulled_jet_projection :
    let L := (Scheme.Modules.pullback f).obj
      (Ambient.tensors (Cone.M d.e) k (d.N+1) m)
    ∃ φ : L.restrict j ⟶ (Scheme.Modules.pullback g).obj
        (d.cocycle n hc r k l hl m).sheaf, Epi φ ∧
      ∀ (P : d.Param n r k) (B : T.Opens) (a : j ''ᵁ B ≤ f ⁻¹ᵁ P.patch.c.base)
        (s : Γ(L,j ''ᵁ B)), φ.app B s = 0 ↔
          tupleMap (induced P.tuple (P.coeffs f a))
            (Ambient.pulledChart k (d.N+1) m P.patch.frame f a s).val = 0 := by
  exact ⟨d.overOpen n hc r k l hl m f j g e, d.overOpen_epi n hc r k l hl m f j g e,
    fun Q _ a => d.overOpen_zero n hc r k l hl m Q f j g e a⟩

#check @pulled_jet_projection
#check @Cone.Data.here_apply
#print axioms pulled_jet_projection
#print axioms WeightCocycle.onPull
#print axioms WeightCocycle.onPull_basis
#print axioms WeightCocycle.onPull_realize
#print axioms BaseSquare.carry
#print axioms BaseSquare.two
#print axioms BaseSquare.carry_on
#print axioms BaseSquare.coefficients
#print axioms BaseSquare.transported
#print axioms BaseSquare.transported_on
#print axioms Cone.Data.tensors
#print axioms Cone.Data.projection
#print axioms Cone.Data.projection_epi
#print axioms Cone.Data.projection_on
#print axioms Cone.Data.here
#print axioms Cone.Data.frame_value
#print axioms Cone.Data.here_on_basis
#print axioms Cone.Data.here_apply
#print axioms Cone.Data.overOpen
#print axioms Cone.Data.overOpen_epi
#print axioms Cone.Data.overOpen_zero

end
end RationalCurves
