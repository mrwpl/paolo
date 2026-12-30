import RationalCurves.NormalizationGluing

/-! The exact sequence with the literal seed tuple as radial vector.
The assertion quantifies over a chart around every point, with the
relative smoothness of the cone derived from the construction. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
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


namespace Data
variable {U : X.Opens} {A B : U.toScheme.Opens} (h : U ≤ Pfaffian.splitOpen i r)

variable (n : ℕ) [SmoothOfRelativeDimension n (overField K X)]
  (hc : CharZero K ∨ IsIso i)

include h hc in
theorem normalized_sequence :
    letI := relative_smooth d.equations n
    letI := SmoothOfRelativeDimension.smooth (n+1) (π₁ d.equations)
    letI := isLocallyFree_omega_of_smooth (π₁ d.equations)
    letI := Omega_isFiniteType (π₁ d.equations)
    ∃ S : Radial.Sequence ((Scheme.Modules.pullback (U.ι ≫ seed d.equations)).obj
          (upstairs d.equations i)) ((Scheme.Modules.pullback U.ι).obj V),
      (ShortComplex.mk S.i S.p S.zero).ShortExact ∧
      S.p = restrictedProjection d.equations i U ∧
      ∀ x : U.toScheme, ∃ A : U.toScheme.Opens, x ∈ A ∧
        ∃ P : d.Chart n r, ∃ a : A ≤ U.ι ⁻¹ᵁ P.c.base,
          ∀ j : Fin (d.N+1),
            Coordinates.probe (toFields d.equations i) (U.ι ≫ seed d.equations)
              (a.trans (Scheme.Hom.preimage_mono U.ι P.c.section_mem))
              (Tangent.d (π₁ d.equations) (P.w j)) (S.inc A 1) =
                (U.ι.appLE P.c.base A a).hom ((seed d.equations).appLE _ _
                  P.c.section_mem (P.w j)) := by
  have := relative_smooth d.equations n
  have := SmoothOfRelativeDimension.smooth (n+1) (π₁ d.equations)
  have := isLocallyFree_omega_of_smooth (π₁ d.equations)
  have := Omega_isFiniteType (π₁ d.equations)
  refine ⟨d.radial h n hc,(d.radial h n hc).exact,rfl,fun x => ?_⟩
  obtain ⟨A,a,⟨Z⟩⟩ := d.axis_cover h n x
  exact ⟨A,a,Z.P,Z.inside,d.radial_seed h n hc Z⟩

end Data
end Cone

#check @Cone.Data.normalized_sequence
#check @Cone.Data.Chart.multiplier_unit
#print axioms Cone.Data.normalized_sequence
#print axioms Jets.dotFirst
#print axioms Jets.dotFirst_mul
#print axioms Jets.separate
#print axioms primitive_column
#print axioms Cone.axis
#print axioms Cone.axis_zero
#print axioms Cone.differential_zero
#print axioms Cone.annihilate
#print axioms Tangent.pull_one_top
#print axioms Tangent.pull_one
#print axioms Cone.inclusion_as_pull
#print axioms Cone.sectionAxis
#print axioms Cone.sectionAxis_pull
#print axioms Cone.sectionAxis_value
#print axioms Cone.Data.Chart.speedOn
#print axioms Cone.Data.Chart.speed_ratio
#print axioms Cone.Data.Chart.speed_scalar
#print axioms Cone.Data.Chart.component
#print axioms Cone.Data.Chart.seedComponent
#print axioms Cone.Data.Chart.seedComponent_unit
#print axioms Cone.Data.Chart.component_basis
#print axioms Cone.Data.Chart.component_sum
#print axioms Cone.Data.Chart.component_axis
#print axioms Cone.Data.Chart.seedComponent_change
#print axioms Cone.Data.Chart.component_change
#print axioms Cone.Data.Chart.seedComponent_res
#print axioms Cone.Data.Chart.component_axis_res
#print axioms Cone.Data.Chart.multiplier
#print axioms Cone.Data.Chart.axis_formula
#print axioms Cone.Data.Chart.multiplier_unique
#print axioms Cone.Data.Chart.multiplier_res
#print axioms Cone.Data.Chart.multiplier_eq
#print axioms Cone.Data.Chart.multiplier_unit
#print axioms Cone.Data.adapted
#print axioms Cone.Data.AxisOpen.restrict
#print axioms Cone.Data.axis_cover
#print axioms Cone.Data.axisTriv
#print axioms Cone.Data.axisTriv_apply
#print axioms Cone.Data.normalize
#print axioms Cone.Data.radial
#print axioms Cone.Data.radial_projection
#print axioms Cone.Data.normalized_local
#print axioms Cone.Data.radial_seed

end
end RationalCurves
