import FanoThreefolds.DoubleSolidCanonical
import FanoThreefolds.DoubleSolidConstructionPicard
import FanoThreefolds.DoubleSolidConstructionFermat

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
universe u
attribute [local instance] FanoThreefolds.doubleSolidCyclicLineInvertible

namespace FanoThreefolds

/-- Geometry and integral invariants of the actual double cover of a smooth quartic. -/
theorem smoothQuarticDoubleSolidStatement_proved : SmoothQuarticDoubleSolidStatement.{u} := by
  intro k _ _ _ F hF smooth
  let X := QuarticDoubleCover F
  let π := quarticDoubleProjection F
  let s := π ≫ projToSpecCoeff k 3
  let H := doubleSolidPullTwist π 1
  let N := doubleSolidTwist k (-2)
  let σ := doubleSolidQuarticPairing F
  obtain ⟨projX, smoothX, integral, d, hp, hH, hw, hA, can, square, ample, anticanAmple, degree,
    vol, iH, root, maximal⟩ := doubleSolid_supplied_polarization_index F hF smooth
  letI : IsIntegral X := integral
  letI : IsProper s := hp
  letI : Stacks.Ample.IsInvertibleModule X H := hH
  obtain ⟨h, generates⟩ := doubleSolid_cover_picard_generates F hF smooth
  obtain ⟨pic, rho⟩ := doubleSolid_picard_of_generates s d H ample degree h generates
  exact ⟨MMP.Mori.isFinite_cyclicCoverToBase N 2 σ (by decide), MMP.Mori.flat_cyclicCoverToBase N 2 σ (by decide),
    doubleSolid_cover_rank_two F, doubleSolid_quartic_branch_agreement F hF, quarticDoubleProjection_hasAlgebra F,
    projX, smoothX, integral, d, hp, hH, hw, hA, can, square, ample, anticanAmple, degree, vol,
    iH, pic, rho, root, maximal⟩

/-- The explicit Fermat cover realizes the invariants over the original ground field. -/
theorem fermatQuarticDoubleSolid_invariants (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] :
    let F := FermatQuartic.fermatPolynomial k
    Nonempty (QuarticDoubleCover F) ∧ QuarticDoubleSolidInvariants (quarticDoubleProjection F) := by
  intro F
  obtain ⟨nonzero, smooth, _, inhabited⟩ := fermatQuarticDoubleSolidExistenceStatement_proved k
  obtain ⟨_, _, _, _, _, invariants⟩ := smoothQuarticDoubleSolidStatement_proved k F nonzero smooth
  exact ⟨inhabited, invariants⟩

end FanoThreefolds
