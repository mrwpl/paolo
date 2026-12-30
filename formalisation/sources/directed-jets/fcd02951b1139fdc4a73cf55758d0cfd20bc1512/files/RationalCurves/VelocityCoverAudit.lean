import RationalCurves.ConeVelocityCover

/-! Existence and local equations on the actual punctured cone.
The test uses a frame pulled up from X, and the kernel is tested on
the full relative tangent sheaf over the chosen affine open. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 4000

variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (X ↘ Spec (CommRingCat.of K))] {V : X.Modules}
  (i : V ⟶ dualSheaf (Omega (X ↘ Spec (CommRingCat.of K)))) [V.IsCoherent] [Mono i]

theorem cone_velocity_checked [Nonempty X] (hp : IsProjectiveOver K X) :
    ∃ d : Cone.Data i, ∀ y : Cone.punctured d.equations,
      Cone.π₂ d.equations y ∈ Pfaffian.regular i →
        ∃ P : d.Patch, y ∈ P.domain ∧ IsAffineOpen P.domain ∧ IsAffineOpen P.first ∧
          (let t := X ↘ Spec (CommRingCat.of K)
           let q := puncturedConeToProduct d.e d.equations (seedLineBundle d.e (𝟙 X))
             d.equations.deg_pos
           let a := q ≫ Limits.pullback.fst t t
           let b := q ≫ Limits.pullback.snd t t
           let w (j : Fin (d.N+1)) := P.trivialize.coord le_rfl
             ((Cone.fibreLine d.equations).res le_top (Cone.tupleSection d.equations j))
           let c := (((b ≫ d.e.emb).appLE P.ambient P.domain P.snd).hom.comp
             (restriction P.chart)).comp (Projective.scalarOn K P.l)
           IsUnit (w P.l) ∧ ∀ z : Γ(dualSheaf (Omega a),P.domain),
             (∃ v, (Limits.pullback.fst (Tangent.dRel t t q)
               ((Scheme.Modules.pullback b).map i)).app P.domain v = z) ↔
             ∀ m : Fin d.system.count, ∑ j : Fin (d.N+1),
               MvPolynomial.eval₂Hom c w ((d.system.polynomial m).coeff j) *
               dualPair z le_rfl ((Omega.universalDerivation a).d (X := op P.domain) (w j)) = 0) := by
  obtain ⟨d⟩ := Cone.data_exists hp i
  refine ⟨d,fun y hy => ?_⟩
  obtain ⟨P,hP⟩ := d.patches y hy
  exact ⟨P,hP,P.affine_domain,P.affine,P.unit,P.direction⟩

#check @cone_velocity_checked
#check @Cone.Data.common_kernel
#check @Cone.Data.Patch.direction
#print axioms Projective.coordinate_in_twist
#print axioms Projective.coordinate_in_line
#print axioms Projective.inFrame
#print axioms Projective.coordinate_scale
#print axioms Cone.parameter
#print axioms Cone.fibreLine
#print axioms Cone.tupleSection
#print axioms Cone.parameter_left
#print axioms Cone.tuple_nonvanishing
#print axioms Cone.projectivize_tuple
#print axioms Cone.scale_tuple
#print axioms Cone.toFields
#print axioms Cone.Data.common_kernel
#print axioms Cone.Data.patches
#print axioms Cone.Data.Patch.generatorOn
#print axioms Cone.Data.Patch.trivialize
#print axioms Cone.Data.Patch.w
#print axioms Cone.Data.Patch.scalar
#print axioms Cone.Data.Patch.unit
#print axioms Cone.Data.Patch.direction
#print axioms cone_velocity_checked

end
end RationalCurves
