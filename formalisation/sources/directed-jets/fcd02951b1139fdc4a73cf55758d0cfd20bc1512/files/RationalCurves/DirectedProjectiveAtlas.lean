import RationalCurves.ReducedCharts

/-! Restriction to any coordinate chart of the regular locus
recovers the entire projective scheme of the directed equations. -/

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

namespace Plot
variable {d f} {n r k : ℕ} (P : d.Plot f n r k)

variable [IsIntegral C] [NeZero k]

open CategoryTheory.Limits
variable (Q : d.Plot f n r k)

theorem image_closure : Set.range P.ι = closure {Q.includeFree Q.point} := by
  rw [P.support,P.same Q]
  rfl

def fiberIso : Proj Q.degree ≅ pullback ((d.gradedRing f k).projChart Q.site) P.ι :=
  ClosedCharts.iso _ P.ι Q.closed Q.point Q.dense_point (P.image_closure Q)

theorem fiber_fst : (P.fiberIso Q).hom ≫
    pullback.fst ((d.gradedRing f k).projChart Q.site) P.ι = Q.closed :=
  ClosedCharts.iso_fst _ P.ι Q.closed Q.point Q.dense_point (P.image_closure Q)

def chart : Proj Q.degree ⟶ P.total :=
  (P.fiberIso Q).hom ≫ pullback.snd _ _

instance chart_open : IsOpenImmersion (P.chart Q) := by
  unfold chart
  infer_instance

@[reassoc]
theorem chart_ι : P.chart Q ≫ P.ι = Q.includeFree := by
  rw [chart,Category.assoc,← pullback.condition,← Category.assoc,P.fiber_fst]
  rfl

theorem chart_π : P.chart Q ≫ P.π =
    Q.closed ≫ (d.gradedRing f k).projToOpen Q.site ≫ Q.site.toOpens.ι := by
  rw [π,P.chart_ι_assoc,includeFree,Category.assoc]
  exact congrArg (fun t => Q.closed ≫ t) ((d.gradedRing f k).projChart_hom Q.site)

theorem chart_range : (P.chart Q).opensRange = P.π ⁻¹ᵁ Q.site.toOpens := by
  let g := (d.gradedRing f k).projChart Q.site
  exact (Scheme.Hom.opensRange_comp_of_isIso (P.fiberIso Q).hom (pullback.snd g P.ι)).trans
    ((Scheme.Hom.opensRange_pullbackSnd g P.ι).trans
      (congrArg (fun U => P.ι ⁻¹ᵁ U) ((d.gradedRing f k).proj_preimage_eq_opensRange Q.site).symm))

def freeIso : Proj Q.degree ≅ (P.π ⁻¹ᵁ Q.site.toOpens).toScheme :=
  IsOpenImmersion.isoOfRangeEq (P.chart Q) (P.π ⁻¹ᵁ Q.site.toOpens).ι
    (by rw [Scheme.Opens.range_ι,← P.chart_range]; rfl)

@[reassoc]
theorem free_compat :
    (P.freeIso Q).hom ≫ (P.π ⁻¹ᵁ Q.site.toOpens).ι ≫ P.ι =
      Proj.map Q.cut Q.irrelevant ≫ (d.gradedRing f k).projChart Q.site := by
  rw [← Category.assoc,freeIso,IsOpenImmersion.isoOfRangeEq_hom_fac,P.chart_ι]
  rfl

end Plot
end
end RationalCurves.Cone.Data
