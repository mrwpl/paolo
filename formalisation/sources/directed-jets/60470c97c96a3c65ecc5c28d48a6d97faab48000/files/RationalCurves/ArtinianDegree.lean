import RationalCurves.SmallFundamentalCycle

/-! A zero cycle of an actual closed subscheme has degree equal to the
sum of lengths over its points, over an algebraically closed field. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory AlgebraicGeometry
universe u
namespace RationalCurves.Positivity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 3600

open AlgebraicGeometry.Intersection
variable (K : Type u) [Field K] [IsAlgClosed K] {X : Scheme.{u}}
  [X.Over (Spec (CommRingCat.of K))] [IsNoetherian X]

theorem small_degree [IsProper (X ↘ Spec (CommRingCat.of K))]
    (I : X.IdealSheafData) (hi : topologicalKrullDim I.subscheme ≤ 0)
    (s : Finset I.subscheme) (hs : ∀ z : I.subscheme, z ∈ s) :
    AlgebraicCycle.degree (k := K) (I.cycle 0) =
      ∑ z ∈ s, (mult (SheafOfModules.unit I.subscheme.ringCatSheaf) z : ℤ) := by
  classical
  let i := I.subschemeι
  have := properFieldScheme_isNoetherian (i ≫ (X ↘ Spec (CommRingCat.of K)))
  let p := X ↘ Spec (CommRingCat.of K)
  unfold AlgebraicCycle.degree
  rw [finsum_eq_sum_of_support_subset _ (s := s.image i)]
  · rw [Finset.sum_image (fun x _ y _ h => i.isClosedEmbedding.injective h)]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hz := isClosed_singleton_of_pointClosureDimension_zero z (small_dimension hi z)
    have hix : IsClosed ({i z} : Set X) := by
      rw [← Set.image_singleton]
      exact i.isClosedEmbedding.isClosedMap _ hz
    have hr : p.residueDegree (i z) = 1 :=
      (p.residueFieldDegree_eq_residueDegree (i z)).symm.trans (residueFieldDegree_eq_one p _ hix)
    have hc : I.cycle 0 (i z) = I.subscheme.fundamentalCycle 0 z :=
      I.cycle_apply_subschemeι 0 z
    change I.cycle 0 (i z) * (p.residueDegree (i z) : ℤ) = _
    rw [hr,hc,small_coeff hi z]
    simp
  · intro x hx
    have h : x ∈ (I.support : Set X) := by
      by_contra hn
      exact hx (mul_eq_zero_of_left (I.cycle_apply_of_notMem_support 0 hn) _)
    rw [← I.range_subschemeι] at h
    obtain ⟨z,rfl⟩ := h
    exact Finset.mem_image.mpr ⟨z,hs z,rfl⟩

end
end RationalCurves.Positivity
