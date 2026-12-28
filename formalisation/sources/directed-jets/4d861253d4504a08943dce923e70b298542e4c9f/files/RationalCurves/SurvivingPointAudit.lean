import RationalCurves.SurvivingPoint
import RationalCurves.ScalarVanishingAtPrime

/-! Test the surviving polynomial against the actual homogeneous prime of the given point. -/
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves
open Cone Cone.Data Ambient CurveDegree
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 3600

variable {K : Type u} [Field K] {X C : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] {d : Data i} {n r k : ℕ}
variable {f : C ⟶ X}

variable (P : d.Plot f n r k) [IsIntegral C] [NeZero k]

variable (R : AlgebraicGeometry.Proj.SchemeOver K)
    [IsIntegral R.scheme] [IsNoetherian R.scheme] [IsProper R.toBase]
    (hR : topologicalKrullDim R.scheme ≤ 1)
    (j : R.scheme ⟶ P.total)

theorem surviving_expanded
    (hn : deg R hR ((Scheme.Modules.pullback (j ≫ P.ι)).obj
      (twist (d.curveLine f) k (d.N+1) k.factorial)) < 0) :
    ∃ (q : Fin k) (I J : Fin (k.factorial / (q.val+1)) → Fin (d.N+1))
      (U : R.scheme.Opens), genericPoint R.scheme ∈ U ∧
      ∀ z ∈ U, ∀ hz : (j ≫ P.π) z ∈ P.site.toOpens,
        Block.minor (P.param.frame f) P.inside q I J
          (fun i => (f.appLE _ _ P.inside).hom (P.param.patch.c.σ (P.param.patch.w i))) ∉
            (Block.prime (j ≫ P.ι) P.site.2 z hz).asHomogeneousIdeal :=
  P.surviving R hR j hn

#check surviving_expanded
#check Block.centre
#check Plot.kernel_mem
#print axioms Ambient.vanishing_scalar
#print axioms Ambient.Block.centre
#print axioms Cone.Data.Plot.atPoint
#print axioms Cone.Data.Plot.chart_point
#print axioms Cone.Data.Plot.kernel_mem
#print axioms Cone.Data.Plot.centreCoeffs
#print axioms Cone.Data.Plot.test
#print axioms Cone.Data.Plot.surviving
#print axioms surviving_expanded
end
end RationalCurves
