import RationalCurves.JetAlgebra.ProjectiveImageFieldMap
import RationalCurves.LurothInclusion
import MiyaokaMori.AlgebraicGeometry.Varieties.Dimension.DimensionFiniteness

/-! Luroth rationality of the actual integral image, preserving original constants.
The supplying field-theoretic theorem is Mathlib's Luroth theorem, via the
narrow first-party original-constants wrapper. The transcendence hypothesis
is proved from actual curve dimension and the pinned Stacks dimension theorem. -/

open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
variable {K : Type u} [Field K]

theorem integralCurve_luroth {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
    (Γ : IntegralCurve K X) (F : Γ.carrier.functionField →+* RatFunc K)
    (hF : ∀ a, F (functionFieldConstants K Γ.carrier a) = algebraMap K (RatFunc K) a) :
    ∃ e : Γ.carrier.functionField ≃+* RatFunc K,
      ∀ a, e (functionFieldConstants K Γ.carrier a) = algebraMap K (RatFunc K) a := by
  letI : IsProper (Γ.carrier ↘ Spec (CommRingCat.of K)) := Γ.isProper
  letI : IsOfFiniteType (Γ.carrier ↘ Spec (CommRingCat.of K)) := {}
  let Y : Variety K := ⟨Γ.carrier⟩
  letI : Algebra K Γ.carrier.functionField := (functionFieldConstants K Γ.carrier).toAlgebra
  have hdim : (Algebra.trdeg K Γ.carrier.functionField).toNat = 1 := by
    have hD := Γ.carrier_dimension
    have htop := (Variety.topologicalKrullDim_eq_trdeg Y).1
    unfold Scheme.dimension at hD
    rw [htop] at hD
    simpa using hD
  have htr : Algebra.Transcendental K Γ.carrier.functionField := by
    rw [← trdeg_ne_zero_iff]
    intro hz
    rw [hz] at hdim
    simp at hdim
  obtain ⟨t,ht⟩ := Algebra.transcendental_def.mp htr
  apply Extension.luroth (functionFieldConstants K Γ.carrier) F hF
  refine ⟨t,fun a ha => ?_⟩
  have he : t = algebraMap K Γ.carrier.functionField a := F.injective (ha.trans (hF a).symm)
  exact ht (he ▸ isAlgebraic_algebraMap a)

theorem projectiveImageCurve_rational {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
    [IsProper (X ↘ Spec (CommRingCat.of K))] (φ : ProjectiveLine K ⟶ X)
    (hφ : φ ≫ (X ↘ Spec (CommRingCat.of K)) = ProjectiveLine K ↘ Spec (CommRingCat.of K))
    (hn : ∃ a b, φ a ≠ φ b) :
    ∃ e : (projectiveImageCurve φ hφ hn).carrier.functionField ≃+* RatFunc K,
      ∀ a, e (functionFieldConstants K (projectiveImageCurve φ hφ hn).carrier a) =
        algebraMap K (RatFunc K) a :=
  integralCurve_luroth (projectiveImageCurve φ hφ hn) (projectiveImageFieldMap φ hφ hn)
    (projectiveImageFieldMap_constants φ hφ hn)

end
end RationalCurves.JetAlgebra
