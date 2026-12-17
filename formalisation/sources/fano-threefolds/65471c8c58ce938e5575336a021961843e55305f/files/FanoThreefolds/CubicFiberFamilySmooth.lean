import FanoThreefolds.PanelBRemainingProposals
import Mathlib.AlgebraicGeometry.PullbackCarrier
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.LocusBaseChange

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds.PanelB.CubicFamily
noncomputable section
variable (k : Type u) [Field k]

instance universalInclusion_isClosedImmersion : IsClosedImmersion (universalInclusion k) :=
  inferInstance

instance secondProjection_isProper : IsProper (secondProjection k) := by
  letI := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 4
  infer_instance

instance universalProjection_isProper : IsProper (universalProjection k) := by
  unfold universalProjection
  infer_instance

instance secondProjection_isSmooth : Smooth (secondProjection k) := by
  letI := Stacks.AlgebraicGeometry.ProjPolyChart.smooth_projToSpecCoeff k 4
  infer_instance

/-- Both maps to the original Spec k agree, before any geometric property is proved. -/
theorem universalProjection_is_over_original_field :
    universalProjection k ≫ coefficientStructure k =
      universalInclusion k ≫ firstProjection k ≫ projToSpecCoeff k 4 := by
  unfold universalProjection
  rw [Category.assoc, ← pullback.condition]

instance coefficientStructure_locallyOfFiniteType : LocallyOfFiniteType (coefficientStructure k) := by
  haveI : Algebra.FiniteType k ↥(coefficientGrading k 0) :=
    MvPolynomial.finiteType_homogeneousSubmodule_zero CoefficientIndex k
  unfold coefficientStructure
  infer_instance

instance coefficientProjectiveSpace_isLocallyNoetherian :
    IsLocallyNoetherian (coefficientProjectiveSpace k) :=
  LocallyOfFiniteType.isLocallyNoetherian (coefficientStructure k)

instance universalProjection_locallyOfFinitePresentation :
    LocallyOfFinitePresentation (universalProjection k) := by infer_instance

/-- The actual full relative smooth-parameter open, constructed without a witness property.
Nonemptiness, its geometric-fiber characterization and Fermat membership are still unproved. -/
def fullSmoothParameterOpen : (coefficientProjectiveSpace k).Opens :=
  ⟨((universalProjection k) ''
      (((universalProjection k).smoothLocus : Set (universalScheme k))ᶜ))ᶜ,
    ((universalProjection k).isClosedMap _
      (universalProjection k).smoothLocus.isOpen.isClosed_compl).isOpen_compl⟩

theorem mem_fullSmoothParameterOpen_iff (a : coefficientProjectiveSpace k) :
    a ∈ fullSmoothParameterOpen k ↔
      ∀ x : universalScheme k, universalProjection k x = a →
        x ∈ (universalProjection k).smoothLocus := by
  change a ∉ (universalProjection k) ''
    (((universalProjection k).smoothLocus : Set (universalScheme k))ᶜ) ↔ _
  constructor
  · intro ha x hx
    by_contra hn
    exact ha ⟨x, hn, hx⟩
  · intro ha ⟨x, hx, hxa⟩
    exact hx (ha x hxa)

/-- The morphism of schemes over this explicitly constructed open is genuinely smooth.
This uses flatness of the open immersion in the base-change theorem, not unproved global
flatness of the hypersurface family. -/
theorem smooth_over_fullSmoothParameterOpen :
    Smooth (universalProjection k ∣_ fullSmoothParameterOpen k) := by
  have hs := Scheme.Hom.smoothLocus_eq_preimage_of_isPullback
    (isPullback_morphismRestrict (universalProjection k) (fullSmoothParameterOpen k)).flip
    (Or.inr (inferInstance : Flat (fullSmoothParameterOpen k).ι))
  rw [← Scheme.Hom.smoothLocus_eq_top_iff, hs]
  apply top_le_iff.mp
  intro x _
  change x.1 ∈ (universalProjection k).smoothLocus
  exact (mem_fullSmoothParameterOpen_iff k (universalProjection k x.1)).1 x.2 x.1 rfl


/-- At a point valued in an extension field, the proper-family open tests all
points of the actual fibre. The flatness hypothesis is on the family morphism;
the parameter point itself may be ramified or nonflat. -/
theorem mem_parameter_open_iff_smooth_fiber
    [Flat (universalProjection k)] {K : Type u} [Field K]
    (p : Spec (.of K) ⟶ coefficientProjectiveSpace k) {T : Scheme.{u}}
    (f : T ⟶ universalScheme k) (s : T ⟶ Spec (.of K)) [LocallyOfFinitePresentation s]
    (sq : IsPullback f s (universalProjection k) p) :
    p (IsLocalRing.closedPoint K) ∈ fullSmoothParameterOpen k ↔ Smooth s := by
  rw [mem_fullSmoothParameterOpen_iff,← Scheme.Hom.smoothLocus_eq_top_iff]
  have loc := Scheme.Hom.smoothLocus_eq_preimage_of_isPullback sq
    (Or.inl (inferInstance : Flat (universalProjection k)))
  constructor
  · intro h
    rw [loc]
    apply top_le_iff.mp
    intro z _
    apply h
    have q := congrArg (fun m : T ⟶ coefficientProjectiveSpace k => m z) sq.w
    simpa only [Scheme.Hom.comp_apply,Subsingleton.elim (s z) (IsLocalRing.closedPoint K)] using q
  · intro h x hx
    obtain ⟨z,hz,_⟩ := Scheme.exists_preimage_of_isPullback sq x (IsLocalRing.closedPoint K) hx
    rw [← hz]
    change z ∈ f ⁻¹ᵁ (universalProjection k).smoothLocus
    simp [←loc,h]
end
end FanoThreefolds.PanelB.CubicFamily
