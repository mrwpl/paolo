import DelPezzo.ClassificationExamples
import DelPezzo.ClassificationPlane
import DelPezzo.ClassificationQuadric

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u
namespace DelPezzo

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}

private theorem classification_models_of_intrinsic (s : X ⟶ Spec (.of k))
    (hX : IsSmoothProjectiveIntegralSurface s) (ha : IntrinsicAnticanonicalAmple s) :
    IsSplitQuadricOver s ∨ ∃ S, IsGeneralPositionPlaneBlowupOver s S := by
  by_cases h : IsSplitQuadricOver s
  · exact Or.inl h
  · exact Or.inr (classification_plane_model_of_not_split s hX ha h)

/-- The empty centre presents the polynomial plane over its coefficient field. -/
theorem classification_emptyPlanePresentation (k : Type u) [Field k] :
    IsGeneralPositionPlaneBlowupOver (projToSpecCoeff k 2) ∅ := by
  classical
  let P := AlgebraicGeometry.Proj (polyGrading k 2)
  let S : Finset P := ∅
  have hp : ∀ p ∈ S, IsClosed ({p} : Set P) := by simp [S]
  let I := OrdinaryCentres.finiteIdeal S (OrdinaryCentres.closed_finset S hp)
  let b := blowUpToBase I
  haveI : IsIso b := isIso_blowUpToBase_of_support_eq_empty I
    ((Scheme.IdealSheafData.coe_support_vanishingIdeal _).trans Finset.coe_empty)
  refine ⟨by simp, planeGeneralPosition_of_card_le_two k ∅ (by simp), hp, (asIso b).symm, ?_⟩
  change inv b ≫ b ≫ projToSpecCoeff k 2 = _
  simp

/-- In particular the plane itself is del Pezzo of degree nine. -/
theorem classification_plane_degree_nine (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] :
    IntrinsicAnticanonicalAmple (projToSpecCoeff k 2) ∧ CanonicalSquareIs (projToSpecCoeff k 2) 9 := by
  simpa using classification_of_plane_model (projToSpecCoeff k 2)
    (polynomialPlane_isSmoothProjectiveIntegralSurface k) ∅ (classification_emptyPlanePresentation k)

/-- The canonical square on any del Pezzo surface lies in the indicated integer interval. -/
theorem classification_range_of_degreeOccurs (k : Type u) [Field k] [IsAlgClosed k]
    [CharZero k] (d : ℤ) (h : DelPezzoDegreeOccurs k d) : 1 ≤ d ∧ d ≤ 9 := by
  obtain ⟨X, s, hX, ha, hd⟩ := h
  letI : IsProjectiveVariety k s := hX.1
  letI : Smooth s := hX.2.1
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  letI : IsNormal X := isNormal_of_isRegular _ (isRegular_of_smooth_over_field s)
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
  rcases classification_models_of_intrinsic s hX ha with hQ | ⟨S, hS⟩
  · have eqn := canonicalSquareIs_unique s hd (classification_of_split_quadric s hX hQ).2
    omega
  · have eqn := canonicalSquareIs_unique s hd (classification_of_plane_model s hX S hS).2
    have bound : S.card ≤ 8 := hS.1
    omega

/-- Book Theorem 2.19, including the canonical squares and all and only the
degrees one through nine over each original field. -/
theorem classificationStatement_proved : ClassificationStatement.{u} := by
  intro k _ _ _
  constructor
  · intro X s hX
    letI : IsProjectiveVariety k s := hX.1
    letI : Smooth s := hX.2.1
    letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
    letI : IsNormal X := isNormal_of_isRegular _ (isRegular_of_smooth_over_field s)
    letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
    refine ⟨?_, fun hQ => (classification_of_split_quadric s hX hQ).2,
      fun S hS => (classification_of_plane_model s hX S hS).2⟩
    refine (surface_anticanonical_iff_intrinsic s hX).trans ⟨classification_models_of_intrinsic s hX, ?_⟩
    rintro (hQ | ⟨S, hS⟩)
    · exact (classification_of_split_quadric s hX hQ).1
    · exact (classification_of_plane_model s hX S hS).1
  · intro d
    exact ⟨classification_range_of_degreeOccurs k d,
      fun h => classification_degreeOccurs_of_range k d h.1 h.2⟩

end DelPezzo
