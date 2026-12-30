import RationalCurves.CoordinatesOfTuples

/-! Independent statement of the chart theorem. The input equations are
the actual homogeneous polynomials and the coefficients of the forms.
Neither a radical nor an assumption on field-valued points occurs. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u v
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3200

open Jets Cone
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] (d : Data i) {r : ℕ}

theorem affine_families_checked (n : ℕ) [SmoothOfRelativeDimension n (overField K X)]
    (hc : CharZero K ∨ IsIso i) {x : X} (hx : x ∈ Pfaffian.splitOpen i r) :
    ∃ P : d.Chart n r, x ∈ P.c.base ∧ P.c.base ≤ Pfaffian.splitOpen i r ∧
      ∀ k : ℕ, ∃ Q : Fin (d.N+1) →
        Trunc (MvPolynomial (Fin k × Fin (r+1)) Γ(X,P.c.base)) (k+1),
      ∀ (R : Type u) [CommRing R] (α : Γ(X,P.c.base) →+* R)
          (z : Fin (d.N+1) → Trunc R (k+1)),
        ((∀ j, atZero k (z j) = α (P.c.σ (P.w j))) ∧
        (∀ j, MvPolynomial.eval₂Hom
          (((reduce (k+1)).comp Polynomial.C).comp (α.comp (fieldOn K P.c.base))) z
            (d.equations.F j) = 0) ∧
        (∀ j, ∑ b, MvPolynomial.eval₂Hom
          (((reduce k).comp Polynomial.C).comp (α.comp (fieldOn K P.c.base)))
          (fun a => cut (Nat.le_succ k) (z a)) ((d.system.polynomial j).coeff b) *
            reduce k (Polynomial.derivative (rep (z b))) = 0)) ↔
        ∃! B : Fin k → Fin (r+1) → R,
          (fun j => push (MvPolynomial.eval₂Hom α (fun a => B a.1 a.2)) (k+1) (Q j)) = z := by
  obtain ⟨P,hP,hU,hk⟩ := d.polynomial_cover n hc hx
  refine ⟨P,hP,hU,fun k => ?_⟩
  obtain ⟨Q,_,ht⟩ := hk k
  exact ⟨Q,ht⟩

#check @Cone.Data.Chart.ambientEquiv
#check @Cone.Data.polynomial_cover
#print axioms affine_families_checked
#print axioms Cone.embed_mono
#print axioms AffinePoint.space
#print axioms AffinePoint.point
#print axioms AffinePoint.lands
#print axioms AffinePoint.read
#print axioms AffinePoint.point_read
#print axioms AffinePoint.point_inj
#print axioms AffinePoint.read_point
#print axioms AffinePoint.change_ring
#print axioms AffinePoint.along
#print axioms Jets.constants
#print axioms Jets.closed
#print axioms Jets.closed_surjective
#print axioms Jets.through
#print axioms EtaleChart.Coordinates.pointed
#print axioms EtaleChart.Coordinates.arc_lift
#print axioms Cone.constant_monomial
#print axioms Cone.coeff_eval
#print axioms Cone.eval_zero_iff
#print axioms Cone.frame_on
#print axioms Cone.twice
#print axioms Cone.transport_coeff
#print axioms Cone.tot
#print axioms Cone.entry
#print axioms Cone.pointOf
#print axioms Cone.entry_pointOf
#print axioms Cone.entry_ext
#print axioms Cone.entry_base_change
#print axioms Cone.toGlobal
#print axioms Cone.toGlobal_inj
#print axioms Cone.toGlobal_point
#print axioms Cone.vector
#print axioms Cone.vector_over
#print axioms Cone.vector_entry
#print axioms Cone.vector_inj
#print axioms Cone.vector_pull
#print axioms Cone.vector_change
#print axioms Cone.scalar_pull
#print axioms Cone.vector_scalars
#print axioms Cone.ideal
#print axioms Cone.equations
#print axioms Cone.inclusion
#print axioms Cone.embed
#print axioms Cone.embed_over
#print axioms Cone.cone_points
#print axioms Cone.puncture_lift
#print axioms Cone.Data.Chart.seedValues
#print axioms Cone.Data.Chart.to_vector
#print axioms Cone.Data.Chart.seed_vector
#print axioms Cone.Data.Chart.at_origin
#print axioms Cone.Data.Chart.coneEquations
#print axioms Cone.Data.Chart.through_seed
#print axioms Cone.Data.Chart.constant_field
#print axioms Cone.Data.Chart.scalar_arc
#print axioms Cone.Data.Chart.origin
#print axioms Cone.Data.Chart.pfaffEquations
#print axioms Cone.Data.Chart.satisfies
#print axioms Cone.Data.Chart.arc_origin
#print axioms Cone.Data.Chart.arc_cone
#print axioms Cone.Data.Chart.arc_pfaff
#print axioms Cone.Data.Chart.from_tuple
#print axioms Cone.Data.Chart.ambientEquiv
#print axioms Cone.Data.Chart.polynomialChart
#print axioms Cone.Data.Chart.coordinates
#print axioms Cone.Data.polynomial_cover

end
end RationalCurves
