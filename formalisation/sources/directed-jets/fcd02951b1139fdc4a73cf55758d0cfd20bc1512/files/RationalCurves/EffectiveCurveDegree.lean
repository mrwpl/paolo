import RationalCurves.LineInjectionDegree
import MiyaokaMori.AlgebraicGeometry.Divisors.Degree.RationalSectionDegree
import MiyaokaMori.AlgebraicGeometry.Divisors.Effective.ZeroSchemeCycleApplyOfCoheightEqOne
import MiyaokaMori.AlgebraicGeometry.Divisors.Effective.ZeroSchemeCycleApplyOfCoheightNeOne
import MiyaokaMori.AlgebraicGeometry.Divisors.Effective.EffectiveCartierCanonicalSection

/-! On an integral curve compare our Cartier degree directly to the
degree of the zero scheme of a canonical section. The coefficient
calculation adapts CurveModuleDegreeDifferenceOfEffective from
MiyaokaMori 19bb10861c147ef393d002cdb03489130b653880, frenzymath,
Apache-2.0. No smoothness of the curve is assumed. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
universe u
namespace RationalCurves.CurveDegree
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 3800

variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [IsIntegral X] [IsNoetherian X] [IsProper (X ↘ Spec (CommRingCat.of K))]

abbrev asCurve (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (CommRingCat.of K))] : AlgebraicGeometry.Proj.SchemeOver K :=
  ⟨X,X ↘ Spec (CommRingCat.of K)⟩

theorem effective (h : topologicalKrullDim X = 1) (D : EffectiveCartierDivisor X) :
    deg (asCurve K X) h.le D.lineBundle =
      AlgebraicCycle.degree (k := K) (D.idealSheaf.cycle 0) := by
  have hd : X.dimension = 0+1 := by unfold Scheme.dimension; rw [h]; simp
  have hσ : D.canonicalSection ≠ 0 := D.canonicalSection_ne_zero
  let v := D.lineBundle.presheaf.germ ⊤ (genericPoint X) trivial
    (show Γ(D.lineBundle,⊤) from D.canonicalSection)
  have hv : v ≠ 0 := germ_nonzero (asCurve K X) D.lineBundle _ hσ
  have hcyc : D.lineBundle.rationalSectionDivisor v =
      (Scheme.idealSheafOfSection D.lineBundle D.canonicalSection).cycle 0 := by
    ext z
    by_cases hz : Order.coheight z = 1
    · exact (Scheme.idealSheafOfSection_cycle_apply_of_coheight_eq_one (k := K) D.lineBundle
        D.canonicalSection hσ 0 hd z hz).symm
    · rw [Scheme.idealSheafOfSection_cycle_apply_of_coheight_ne_one D.lineBundle D.canonicalSection
        hσ 0 z hz]
      exact Scheme.Modules.rationalSectionOrd_eq_zero_of_coheight_ne_one D.lineBundle _ hz
  rw [D.idealSheafOfSection_canonicalSection] at hcyc
  rw [← hcyc]
  exact Intersection.curveModuleDegree_value_unique _ _ (spec (asCurve K X) h.le D.lineBundle)
    (MiyaokaMori.RationalSectionDegree.hasCurveModuleDegree_degree_rationalSectionDivisor
      (k := K) (show IsProperOver K X from inferInstanceAs (IsProper (X ↘ Spec (CommRingCat.of K))))
      h.le D.lineBundle v hv)

end
end RationalCurves.CurveDegree
