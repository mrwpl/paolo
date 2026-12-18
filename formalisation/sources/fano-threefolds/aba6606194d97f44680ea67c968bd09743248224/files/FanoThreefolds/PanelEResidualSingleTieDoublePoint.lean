import FanoThreefolds.PanelEResidualSingleTieProjectedContradiction
import FanoThreefolds.PanelEResidualSingleTieWitness
import FanoThreefolds.PanelEPointNonzeroCompleteBase

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)

namespace FanoThreefolds.PanelE

/-- The complete ample anticanonical system on the small-field model cannot have a
doubled closed point when its base has dimension at most one. -/
theorem anticanonical_no_doubled_point_by_singleTie {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{0}} (s : X ⟶ Spec (.of k)) [pr : IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3) :
    let A := sheafDual (canonicalBundle s)
    letI := PanelG.threefoldAnticanonicalInvertible s dim
    Scheme.Modules.IsAmple X A → topologicalKrullDim (fixedCompleteBaseIdeal A).subscheme ≤ 1 →
    ∀ x : X, IsClosed ({x} : Set X) →
      ¬ AlgebraicGeometry.IdealSheafData.stalk (fixedCompleteBaseIdeal A) x ≤
        maximalIdeal (X.presheaf.stalk x)^2 := by
  let A := sheafDual (canonicalBundle s)
  letI : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
  letI : IsProper s := isProper_of_isProjectiveMorphism s pr.isProjective
  let line := projToSpecCoeff k 1
  let W : Scheme.{0} := pullback s line
  let p : W ⟶ X := pullback.fst s line
  letI sv : AlgebraicGeometry.IsSmoothVariety k (p ≫ s) := productDatum_smoothVariety s
  letI : IsLocallyNoetherian W := @LocallyOfFiniteType.isLocallyNoetherian _ _ (p ≫ s)
    sv.toLocallyOfFiniteType (isLocallyNoetherian_Spec.mpr inferInstance)
  letI : CompactSpace W := @QuasiCompact.compactSpace_of_compactSpace _ _ (p ≫ s)
    sv.toQuasiCompact PrimeSpectrum.compactSpace
  letI : IsNormal W := @isNormal_of_smooth_over_field k _ W (p ≫ s) sv.toSmooth
  letI : IsIntegral W := sv.toIsVariety.toIsIntegral
  refine fun ample small x closed twice => ?_
  obtain ⟨v, nz⟩ := exists_nonzero_of_complete_base_dimension_lt A
    (small.trans_lt (by rw [dim]; decide))
  obtain ⟨D, K, cart, ⟨e⟩, base, _, witness⟩ :=
    singleTie_exists_on_actual_product s dim ample x closed twice v nz
  exact singleTie_projected_witness_impossible s p A ample small (K := K) cart e base witness

end FanoThreefolds.PanelE
