import RationalCurves.DirectedProjectiveAtlas

/-! Type checks spelling out the closure, its fibres over regular
opens, and the original coefficient ideal defining the Proj morphism. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves
open Cone Cone.Data
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3400
open Jets
attribute [local instance] MvPolynomial.weightedGradedAlgebra

variable {K : Type u} [Field K] {X C : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] (d : Data i) (f : C ⟶ X)

variable {d f} {n r k : ℕ} [IsIntegral C] [NeZero k] (P Q : d.Plot f n r k)

theorem directed_equations_checked
    (z : (Ambient.algebra ((Scheme.Modules.pullback f).obj (M d.e)) k (d.N+1)).sectionsRing
      Q.site.toOpens) :
    Q.cut z = 0 ↔
    Ambient.localPoly k (d.N+1) (Q.param.frame f) Q.inside Q.site.2 z ∈
      (Q.param.patch.family.base (f.appLE Q.param.patch.c.base Q.site.toOpens Q.inside).hom).ideal k :=
  Q.equations z

theorem directed_closure_checked :
    IsIntegral P.total ∧ IsClosedImmersion P.ι ∧
    IsProper (P.ι ≫ (Scheme.relativeProj (Ambient.algebra (d.curveLine f) k (d.N+1))).hom) ∧
    Surjective (P.ι ≫ (Scheme.relativeProj (Ambient.algebra (d.curveLine f) k (d.N+1))).hom) ∧
    Set.range P.ι = closure (Set.range (Proj.map Q.cut Q.irrelevant ≫
      (d.gradedRing f k).projChart Q.site)) :=
  ⟨P.integral_total,P.immersion,P.proper,P.onto_base,(P.closure_free Q).symm⟩

theorem directed_projective_chart_checked :
    IsClosedImmersion (Proj.map Q.cut Q.irrelevant) ∧
    ∃ e : Proj (MvPolynomial.weightedHomogeneousSubmodule Γ(C,Q.site.toOpens)
          (fun j : Fin k × Fin (r+1) => j.1.val + 1)) ≅
          ((P.ι ≫ (d.projective f k).hom) ⁻¹ᵁ Q.site.toOpens).toScheme,
       e.hom ≫ ((P.ι ≫ (d.projective f k).hom) ⁻¹ᵁ Q.site.toOpens).ι ≫ P.ι =
         Proj.map Q.cut Q.irrelevant ≫ (d.gradedRing f k).projChart Q.site :=
  ⟨Q.closed_immersion,P.freeIso Q,P.free_compat Q⟩

#check @directed_equations_checked
#check @directed_closure_checked
#check @directed_projective_chart_checked
#check @Cone.Data.plots
#print axioms directed_equations_checked
#print axioms directed_closure_checked
#print axioms directed_projective_chart_checked
#print axioms Cone.Data.Plot.integral
#print axioms Cone.Data.Plot.integral_total
#print axioms Cone.Data.Plot.immersion
#print axioms Cone.Data.Plot.proper
#print axioms Cone.Data.Plot.dominant
#print axioms Cone.Data.Plot.chart_open
#print axioms Cone.Data.Plot.closed_immersion
#print axioms Cone.Data.gradedRing
#print axioms Cone.Data.plots
#print axioms Cone.Data.Plot.poly
#print axioms Cone.Data.Plot.degree
#print axioms Cone.Data.Plot.ambient
#print axioms Cone.Data.Plot.cut
#print axioms Cone.Data.Plot.equations
#print axioms Cone.Data.Plot.onto
#print axioms Cone.Data.Plot.replaceParam
#print axioms Cone.Data.Plot.shrink
#print axioms Cone.Data.Plot.change
#print axioms Cone.Data.Plot.change_zero
#print axioms Cone.Data.Plot.restrict
#print axioms Cone.Data.Plot.restrict_zero
#print axioms Cone.Data.Plot.irrelevant
#print axioms Cone.Data.Plot.closed
#print axioms Cone.Data.Plot.includeFree
#print axioms Cone.Data.Plot.has_variable
#print axioms Cone.Data.Plot.point
#print axioms Cone.Data.Plot.dense_point
#print axioms Cone.Data.Plot.center
#print axioms Cone.Data.Plot.zero_prime
#print axioms Cone.Data.Plot.reframe
#print axioms Cone.Data.Plot.smaller
#print axioms Cone.Data.Plot.same
#print axioms Cone.Data.Plot.mem_base
#print axioms Cone.Data.Plot.total
#print axioms Cone.Data.Plot.ι
#print axioms Cone.Data.Plot.π
#print axioms Cone.Data.Plot.support
#print axioms Cone.Data.Plot.range_free
#print axioms Cone.Data.Plot.closure_free
#print axioms Cone.Data.Plot.in_open
#print axioms Cone.Data.Plot.onto_base
#print axioms ClosedCharts.by_range
#print axioms ClosedCharts.same_ideal
#print axioms ClosedCharts.iso
#print axioms ClosedCharts.iso_fst
#print axioms Cone.Data.Plot.image_closure
#print axioms Cone.Data.Plot.fiberIso
#print axioms Cone.Data.Plot.fiber_fst
#print axioms Cone.Data.Plot.chart
#print axioms Cone.Data.Plot.chart_ι
#print axioms Cone.Data.Plot.chart_π
#print axioms Cone.Data.Plot.chart_range
#print axioms Cone.Data.Plot.freeIso
#print axioms Cone.Data.Plot.free_compat
end
end RationalCurves
