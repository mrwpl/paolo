import RationalCurves.ProjOverCurve
import RationalCurves.ProjectiveCoordinates

/-! The proper ambient bundle over the original base. Check the
polynomial charts against the actual weighted symmetric algebra,
including each dual generator. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3200

variable {C : Scheme.{u}} (L : C.Modules) [L.IsLineBundle] (k r : ℕ)

theorem ambient_space_checked :
    let V : Fin k → C.Modules := fun _ => ⨁ fun _ : Fin r => L
    letI : ∀ q, (V q).IsLocallyFree := Ambient.lf L k r
    letI : ∀ q, (V q).IsFiniteType := Ambient.ft L k r
    IsProper (Scheme.relativeProj (Scheme.weightedSymAlgebra V)).hom :=
  Ambient.proper L k r

open Ambient

theorem ambient_ring_checked {U : C.Opens} (hu : IsAffineOpen U) {x : Γ(L,U)}
    (e : IsFrame L U x) :
    ∃ φ : (Scheme.weightedSymAlgebra (blocks L k r)).sectionsRing U ≃+*
        MvPolynomial (Fin k × Fin r) Γ(C,U),
      (∀ m z, z ∈ (algebra L k r).sectionsGrading U m ↔
        (φ z).IsWeightedHomogeneous (fun a => a.1.val+1) m) ∧
      (∀ z, φ ((algebra L k r).sectionsUnitHom U z) = MvPolynomial.C z) ∧
      (∀ q j, φ (Scheme.weightedSymAlgebra.genSections (blocks L k r) U q
         (dualBlock r e le_rfl j)) = MvPolynomial.X (q,j)) :=
  ⟨localPoly k r e le_rfl hu,local_weight k r e le_rfl hu,local_scalar k r e le_rfl hu,
    local_generator k r e le_rfl hu⟩

#check @ambient_space_checked
#check @ambient_ring_checked
#check @WeightedAtlas.exists_same_degree
#check @Ambient.polynomial_change
#print axioms ambient_space_checked
#print axioms ambient_ring_checked
#print axioms Ambient.rank
#print axioms Ambient.blocks
#print axioms Ambient.algebra
#print axioms Ambient.space
#print axioms Ambient.space_eq
#print axioms Ambient.pull_algebra
#print axioms Ambient.dualLinear
#print axioms Ambient.dualBlock
#print axioms Ambient.dualBlock_change
#print axioms Ambient.dualBlock_res
#print axioms Ambient.symEquiv
#print axioms Ambient.polys
#print axioms Ambient.polys_weight
#print axioms Ambient.polys_scalar
#print axioms Ambient.polys_generator
#print axioms Ambient.basis
#print axioms Ambient.localPoly
#print axioms Ambient.local_weight
#print axioms Ambient.local_scalar
#print axioms Ambient.variableSection
#print axioms Ambient.local_generator
#print axioms Ambient.variableSection_res
#print axioms Ambient.variableSection_change
#print axioms Ambient.polynomial_symm_C
#print axioms Ambient.polynomial_symm_X
#print axioms Ambient.polynomial_res
#print axioms Ambient.polynomial_change
#print axioms Ambient.Vars
#print axioms Ambient.weights
#print axioms Ambient.positive
#print axioms Ambient.frame_cover
#print axioms Ambient.atlas
#print axioms WeightedAtlas.cover
#print axioms WeightedAtlas.unit_bijective
#print axioms WeightedAtlas.finite
#print axioms WeightedAtlas.proper_chart
#print axioms WeightedAtlas.proper
#print axioms Ambient.proper
#print axioms WeightedAtlas.coord
#print axioms WeightedAtlas.coord_degree
#print axioms WeightedAtlas.coord_cover
#print axioms WeightedAtlas.exists_same_degree

end
end RationalCurves
