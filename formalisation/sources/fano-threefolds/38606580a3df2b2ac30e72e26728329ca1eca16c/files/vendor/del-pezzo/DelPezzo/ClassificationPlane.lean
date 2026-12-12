import DelPezzo.ClassificationProposal
import DelPezzo.PlaneModel
import DelPezzo.OrdinaryCentres
import DelPezzo.BlowupCriterion

open CategoryTheory AlgebraicGeometry TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u

namespace DelPezzo

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
  (s : X ⟶ Spec (.of k)) (hX : IsSmoothProjectiveIntegralSurface s)

include hX

/-- The ordinary plane centres of a nonquadric del Pezzo surface form a set of
at most eight points in del Pezzo general position over the original field. -/
theorem classification_plane_model_of_not_split (ha : IntrinsicAnticanonicalAmple s)
    (hn : ¬ IsSplitQuadricOver s) : ∃ S, IsGeneralPositionPlaneBlowupOver s S := by
  letI : AlgebraicGeometry.IsProjectiveVariety k s := hX.1
  letI : MMP.Mori.IsVariety k s := hX.1.toIsVariety
  letI : Smooth s := hX.2.1
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  letI : IsNormal X := isNormal_of_isRegular X (isRegular_of_smooth_over_field s)
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
  have ample := (surface_anticanonical_iff_intrinsic s hX).2 ha
  obtain ⟨π, hbir, hover⟩ := planeModelStatement_proved k X s hX ample hn
  obtain ⟨S, hc, hp, e, he⟩ := ordinaryCentresStatement_proved k X s hX ample π hbir hover
  let p := projToSpecCoeff k 2
  let I := OrdinaryCentres.finiteIdeal S hc
  let b := blowUpToBase I ≫ p
  have triangle : e.hom ≫ b = s :=
    (Category.assoc e.hom (blowUpToBase I) p).symm.trans ((congrArg (· ≫ p) he).trans hover)
  have hB := OrdinaryCentres.finiteBlowup_isSurface p (polynomialPlane_isSmoothProjectiveIntegralSurface k) S hc hp
  have sq := BlowupCriterion.canonicalSquareIsoSurface s b hX hB e triangle
    (BlowupCriterion.planeBlowup_canonicalSquare k S hc hp)
  have pos := canonicalSquareIs_pos_of_anticanonical s ((MMP.Mori.isSmoothScheme_iff s).2 hX.2.1)
    hX.2.2 ample sq
  have bound : S.card ≤ 8 := by omega
  have inv : e.inv ≫ s = b := e.inv_comp_eq.mpr triangle.symm
  have upstairs := intrinsicAnticanonicalAmple_of_iso e.symm s hX ha
  rw [show e.symm.hom ≫ s = b from inv] at upstairs
  have hgp := (blowupCriterionStatement_proved k S hp bound).1
    ⟨hB, (surface_anticanonical_iff_intrinsic b hB).2 upstairs⟩
  exact ⟨S, bound, hgp, hp, e, triangle⟩

/-- A presentation by a plane blowup in del Pezzo general position makes the
anticanonical bundle ample and determines its square, including the empty centre. -/
theorem classification_of_plane_model (S : Finset (AlgebraicGeometry.Proj (polyGrading k 2)))
    (hS : IsGeneralPositionPlaneBlowupOver s S) :
    IntrinsicAnticanonicalAmple s ∧ CanonicalSquareIs s (9 - (S.card : ℤ)) := by
  obtain ⟨bound, hgp, hp, e, triangle⟩ := hS
  let hc := OrdinaryCentres.closed_finset S hp
  let p := projToSpecCoeff k 2
  let b := blowUpToBase (OrdinaryCentres.finiteIdeal S hc) ≫ p
  have hB := OrdinaryCentres.finiteBlowup_isSurface p (polynomialPlane_isSmoothProjectiveIntegralSurface k) S hc hp
  have hdel := (blowupCriterionStatement_proved k S hp bound).2 hgp
  have upstairs := intrinsicAnticanonicalAmple_of_iso e b hB
    ((surface_anticanonical_iff_intrinsic b hB).1 hdel.2)
  change e.hom ≫ b = s at triangle
  rw [triangle] at upstairs
  exact ⟨upstairs, BlowupCriterion.canonicalSquareIsoSurface s b hX hB e triangle
    (BlowupCriterion.planeBlowup_canonicalSquare k S hc hp)⟩

end DelPezzo
