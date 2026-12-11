import FanoThreefolds.ClaudeGenusEightExistenceUnit05
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.RelativeDimensionLocal

/-! The largest open on which a morphism is smooth of a given relative dimension, and the
reduction of the witness to a local statement at the points over one rational point. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u

namespace FanoThreefolds.PanelE.Claude20261209.GenusEight
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

namespace Locus

/-- The union of all opens on which `f` is smooth of relative dimension `n`. -/
def goodOpen {X Y : Scheme.{u}} (f : X ⟶ Y) (n : ℕ) : X.Opens :=
  sSup {V : X.Opens | SmoothOfRelativeDimension n (V.ι ≫ f)}

theorem mem_goodOpen {X Y : Scheme.{u}} (f : X ⟶ Y) (n : ℕ) {V : X.Opens}
    (hV : SmoothOfRelativeDimension n (V.ι ≫ f)) {x : X} (hx : x ∈ V) : x ∈ goodOpen f n :=
  Opens.mem_sSup.mpr ⟨V, hV, hx⟩

private theorem dimAt_congr {X Y : Scheme.{u}} (f : X ⟶ Y) (a b : X) (h : a = b) :
    topologicalKrullDimAt (f.fiber (f a)) (f.asFiber a) =
      topologicalKrullDimAt (f.fiber (f b)) (f.asFiber b) := h ▸ rfl

theorem smoothOfRelativeDimension_goodOpen {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFinitePresentation f] (n : ℕ) :
    SmoothOfRelativeDimension n ((goodOpen f n).ι ≫ f) := by
  let D := goodOpen f n
  have pick (x : D) : ∃ V : X.Opens, SmoothOfRelativeDimension n (V.ι ≫ f) ∧ x.1 ∈ V :=
    Opens.mem_sSup.mp x.2
  haveI : Smooth (D.ι ≫ f) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq, eq_top_iff]
    intro x _
    obtain ⟨V, hV, hx⟩ := pick x
    haveI := hV
    haveI : Smooth (V.ι ≫ f) := SmoothOfRelativeDimension.smooth n _
    have h := (V.ι ≫ f).smoothLocus_eq_top
    rw [← Scheme.Hom.preimage_smoothLocus_eq] at h
    have h' : (⟨x.1, hx⟩ : V.toScheme) ∈ V.ι ⁻¹ᵁ f.smoothLocus := h ▸ trivial
    exact h'
  refine smoothOfRelativeDimension_ι_of_fiberDimensionAt_eq f D fun x => ?_
  obtain ⟨V, hV, hx⟩ := pick x
  haveI := hV
  exact (dimAt_congr f _ _ rfl).trans
    ((dimAt_congr f _ _ (by simp)).trans
      (fiberDimensionAt_eq_of_smoothOfRelativeDimension_ι (n := n) f (U := V) ⟨x.1, hx⟩))

end Locus

instance project_presentation (k : Type u) [Field k] :
    LocallyOfFinitePresentation (Ring.project k) := by
  letI : Smooth (projToSpecCoeff (Coeff k) 14) :=
    Stacks.AlgebraicGeometry.ProjPolyChart.smooth_projToSpecCoeff (Coeff k) 14
  letI : IsLocallyNoetherian (AlgebraicGeometry.Proj (polyGrading (Coeff k) 14)) :=
    LocallyOfFiniteType.isLocallyNoetherian (projToSpecCoeff (Coeff k) 14)
  dsimp only [Ring.project]
  infer_instance

/-- The witness follows from smoothness of relative dimension three of the universal family
near every point over one independent rational point with nonempty fibre. -/
theorem witness_of_local (k : Type u) [Field k] (L₀ : Fin 5 → Lin k)
    (loc : ∀ x, Ring.project k x = point k L₀ (IsLocalRing.closedPoint k) →
      ∃ V : (Ring.univ k).subscheme.Opens, x ∈ V ∧
        SmoothOfRelativeDimension 3 (V.ι ≫ Ring.project k))
    (some : ∃ x, Ring.project k x = point k L₀ (IsLocalRing.closedPoint k))
    (minor : ∃ s : Fin 5 ↪ Fin 15, specialize k L₀ (minorPoly k s) ≠ 0) : Witness k := by
  refine ⟨Locus.goodOpen (Ring.project k) 3,
    Locus.smoothOfRelativeDimension_goodOpen (Ring.project k) 3, L₀, ?_, some, minor⟩
  intro x hx
  obtain ⟨V, hxV, hV⟩ := loc x hx
  exact Locus.mem_goodOpen (Ring.project k) 3 hV hxV

end
end FanoThreefolds.PanelE.Claude20261209.GenusEight
