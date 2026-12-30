import RationalCurves.QuotientBasis

/-! Free affine plots form a basis on the inverse image of the regular locus.
No assumption about the complement in the curve is needed. -/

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


variable (P : d.Param n r k) (f : C ⟶ X) (j : T ⟶ C) (g : T ⟶ Y)
  (e : j ≫ f = g ≫ l)
  [IsOpenImmersion j]

def freeAt (U : T.Opens) : Prop :=
  IsAffineOpen (j ''ᵁ U) ∧ Nonempty (j ''ᵁ U : C.Opens) ∧
    ∃ Q : d.Param n r k, j ''ᵁ U ≤ f ⁻¹ᵁ Q.patch.c.base

include hl e hc in
theorem freeAt_cover (U : T.Opens) (x : T) (hx : x ∈ U) :
    ∃ W : T.Opens, x ∈ W ∧ W ≤ U ∧ d.freeAt n r k f j W := by
  have h : f (j x) ∈ Pfaffian.splitOpen i r := by
    change (j ≫ f) x ∈ _
    rw [e]
    exact hl (g x)
  obtain ⟨P,hp⟩ := d.plots f n hc k h
  obtain ⟨A,ha,hle,hx',_⟩ := exists_affine_frame_le (d.curveLine f)
    (p := j x) (U := j ''ᵁ U ⊓ P.site.toOpens) ⟨(j.apply_mem_image_iff).mpr hx,hp⟩
  have ht : A ≤ j ''ᵁ U := hle.trans inf_le_left
  refine ⟨j ⁻¹ᵁ A,hx',(j.preimage_mono ht).trans (j.preimage_image_eq U).le,?_⟩
  unfold freeAt
  rw [j.image_preimage_eq_opensRange_inf,inf_eq_right.mpr (ht.trans (j.image_le_opensRange U))]
  exact ⟨ha,⟨j x,hx'⟩,P.param,(hle.trans inf_le_right).trans P.inside⟩

end
end RationalCurves.Cone.Data
