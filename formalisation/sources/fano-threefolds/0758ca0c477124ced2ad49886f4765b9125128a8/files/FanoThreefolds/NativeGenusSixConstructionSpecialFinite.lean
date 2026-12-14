import FanoThreefolds.NativeGenusSixConstructionSpecialProjectionCharts
import FanoThreefolds.NativeGenusSixConstructionSpecialChartAlgebra
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.UniversallyBoundedFinite
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.LocalAtTarget
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.AlgClosedField
import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteLocallyFreeProper

open AlgebraicGeometry CategoryTheory Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)

universe u

namespace FanoThreefolds.PanelE.GenusSix.DirectionChart

private theorem rank_on_affine_preimage {X Y : Scheme.{u}} (π : X ⟶ Y)
    (U : X.Opens) (V : Y.Opens) (pre : π ⁻¹ᵁ V = U) (hu : IsAffineOpen U) (hv : IsAffineOpen V)
    (φ : Γ(Y,V) →+* Γ(X,U)) (triangle : U.ι ≫ π =
      U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ) ≫ hv.fromSpec)
    (h : Stacks.Morphisms.IsFiniteLocallyFreeOfRank (Spec.map (CommRingCat.ofHom φ)) 2) :
    Stacks.Morphisms.IsFiniteLocallyFreeOfRank (π ∣_ V) 2 := by
  subst U
  have factor : π ∣_ V = hu.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom φ) ≫ hv.isoSpec.inv := by
    apply (cancel_mono V.ι).mp
    rw [morphismRestrict_ι]
    simpa only [Category.assoc, IsAffineOpen.isoSpec_inv_ι, IsAffineOpen.isoSpec_hom] using triangle
  rw [factor]
  exact Stacks.Morphisms.isFiniteLocallyFreeOfRank_precomp hu.isoSpec _
    (Stacks.Morphisms.isFiniteLocallyFreeOfRank_postcomp hv.isoSpec.symm _ h)

variable {k : Type u} [Field k] [CharZero k] {ι : Type*}
variable (G : ι → polyGrading k 6 2) (F : polyGrading k 7 2) (hc : Square.vertexScalar F ≠ 0)

theorem dirChart_cover : TopologicalSpace.IsOpenCover (dirChart G) := by
  apply top_le_iff.mp
  intro y _
  obtain ⟨a,ha⟩ := Stacks.ProjectiveSpace.exists_mem_basicOpen_X (R := k) (σ := Fin 7) (dirIncl G y)
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨a,ha⟩

/-- The direction projection is finite locally free of rank two on its actual target. -/
theorem specialProjection_rank_two :
    Stacks.Morphisms.IsFiniteLocallyFreeOfRank (specialProjection G F hc) 2 := by
  change Stacks.Morphisms.IsFiniteLocallyFreeOfRank.property 2 (specialProjection G F hc)
  apply IsZariskiLocalAtTarget.of_iSup_eq_top (P := Stacks.Morphisms.IsFiniteLocallyFreeOfRank.property 2)
    (dirChart G) (dirChart_cover G)
  intro a
  let φ := baseChartMap G F hc a
  letI : Algebra (sectionRing G a) (sectionRing (fullForms G F) a.succ) := φ.toAlgebra
  obtain ⟨b, _, _⟩ := chartBasis G F hc a
  have localRank : Stacks.Morphisms.IsFiniteLocallyFreeOfRank (Spec.map (CommRingCat.ofHom φ)) 2 :=
    (Stacks.Morphisms.isFiniteLocallyFreeOfRank_specMap_iff
      (R := sectionRing G a) (A := sectionRing (fullForms G F) a.succ) 2).mpr
      (Module.IsFiniteLocallyFreeOfRank.of_basis b)
  exact rank_on_affine_preimage (specialProjection G F hc) _ _ (specialProjection_preimage G F hc a)
    (isAffineOpen_subschemeChart (sheetIncl G F) a.succ) (isAffineOpen_subschemeChart (dirIncl G) a)
    φ (specialProjection_chart G F hc a) localRank

theorem specialProjection_finite_flat_surjective :
    IsFinite (specialProjection G F hc) ∧ Flat (specialProjection G F hc) ∧
      Surjective (specialProjection G F hc) := by
  letI := specialProjection_rank_two G F hc
  exact ⟨Stacks.Morphisms.isFinite_of_isFiniteLocallyFreeOfRank _ 2,
    Stacks.Morphisms.flat_of_isFiniteLocallyFreeOfRank _ 2,
    Stacks.Morphisms.surjective_of_isFiniteLocallyFreeOfRank _ 2 (by decide)⟩

end FanoThreefolds.PanelE.GenusSix.DirectionChart
