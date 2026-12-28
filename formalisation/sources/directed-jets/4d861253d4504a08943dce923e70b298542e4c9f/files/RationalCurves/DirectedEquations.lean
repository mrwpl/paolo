import RationalCurves.AmbientPolarization

/-! On a nonempty affine inside a coordinate chart of the regular
locus, impose *all* coefficients of the cone and differential equations.
The graded quotient is a polynomial ring even after base change. -/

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

abbrev gradedRing (k : ℕ) :=
  (Ambient.algebra (d.curveLine f) k (d.N+1)).toGradedAffineAlgebra

structure Plot (n r k : ℕ) where
  site : C.AffineZariskiSite
  param : d.Param n r k
  inside : site.toOpens ≤ f ⁻¹ᵁ param.patch.c.base
  inhabited : Nonempty site.toOpens

theorem plots (n : ℕ) [SmoothOfRelativeDimension n (overField K X)]
    (hc : CharZero K ∨ IsIso i) {r : ℕ} (k : ℕ) [NeZero k]
    {x : C} (hx : f x ∈ Pfaffian.splitOpen i r) :
    ∃ P : d.Plot f n r k, x ∈ P.site.toOpens := by
  obtain ⟨p,hp⟩ := d.cover n hx
  obtain ⟨g,hg⟩ := p.universal_exists hc hp k
  obtain ⟨U,ha,hu,hx',_,_⟩ := exists_affine_frame_le (d.curveLine f)
    (p := x) (U := f ⁻¹ᵁ p.c.base) hp
  exact ⟨⟨⟨U,ha⟩,⟨p,⟨f x,hp⟩,g,hg⟩,hu,⟨x,hx'⟩⟩,hx'⟩

namespace Plot
variable {d f} {n r k : ℕ} (P : d.Plot f n r k)

abbrev poly := Parameters k (Fin (r+1)) Γ(C,P.site.toOpens)
abbrev degree := MvPolynomial.weightedHomogeneousSubmodule Γ(C,P.site.toOpens)
  (wt : Fin k × Fin (r+1) → ℕ)

def ambient := Ambient.localPoly k (d.N+1) (P.param.frame f) P.inside P.site.2

def cut : (d.gradedRing f k).grading P.site →+*ᵍ P.degree where
  toRingHom := (tupleMap (induced P.param.tuple (P.param.coeffs f P.inside))).toRingHom.comp
    P.ambient.toRingHom
  map_mem := by
    intro m z hz
    exact (induced_graded P.param.graded (P.param.coeffs f P.inside)).image
      ((Ambient.local_weight k (d.N+1) (P.param.frame f) P.inside P.site.2 m z).mp hz)

theorem equations (z : (Ambient.algebra (d.curveLine f) k (d.N+1)).sectionsRing P.site.toOpens) :
    P.cut z = 0 ↔ P.ambient z ∈ (P.param.patch.family.base (P.param.coeffs f P.inside)).ideal k := by
  rw [← ((P.param.patch.is_chart P.param.universal).base (P.param.coeffs f P.inside)).kernel]
  exact Iff.rfl

theorem onto (m : ℕ) (q : P.poly) (hq : q ∈ P.degree m) :
    ∃ z ∈ (d.gradedRing f k).grading P.site m, P.cut z = q := by
  obtain ⟨p,hp,ep⟩ := (induced_graded P.param.graded (P.param.coeffs f P.inside)).preimage
    ((P.param.patch.is_chart P.param.universal).base (P.param.coeffs f P.inside)).surjective
    (m := m) (q := q) hq
  refine ⟨P.ambient.symm p,?_,?_⟩
  · apply (Ambient.local_weight k (d.N+1) (P.param.frame f) P.inside P.site.2 m _).mpr
    change (P.ambient (P.ambient.symm p)).IsWeightedHomogeneous wt m
    rwa [RingEquiv.apply_symm_apply]
  · change (tupleMap _).toRingHom (P.ambient (P.ambient.symm p)) = q
    rwa [RingEquiv.apply_symm_apply]

end Plot
end
end RationalCurves.Cone.Data
