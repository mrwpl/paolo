import DelPezzo.ClassificationProposal
import DelPezzo.GeneralPositionOpen
import DelPezzo.BlowupCriterion

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)

universe u
namespace DelPezzo

/-- Every degree from one through nine occurs over the prescribed ground field.
The configuration has exactly `9 - d` points, including the empty configuration
in degree nine. -/
theorem classification_degreeOccurs_of_range (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (d : ℤ) (h1 : 1 ≤ d) (h9 : d ≤ 9) : DelPezzoDegreeOccurs k d := by
  classical
  let r := (9 - d).toNat
  have hr : (r : ℤ) = 9 - d := Int.toNat_of_nonneg (by omega)
  have hbound : r ≤ 8 := by omega
  obtain ⟨_, _, test, q, member⟩ := generalPositionOpenStatement_proved.{u} k r hbound
  obtain ⟨distinct, position⟩ := (test q).1 member
  let S := PlaneConfiguration.markedSet k q
  have card : S.card = r := PlaneConfiguration.card_markedSet k q distinct
  have hp : ∀ p ∈ S, IsClosed ({p} : Set (PlaneConfiguration.plane k).left) := by
    intro p h
    obtain ⟨i, rfl⟩ := (PlaneConfiguration.mem_markedSet k q p).1 h
    exact PlaneConfiguration.value_isClosed k (q i)
  let hc := OrdinaryCentres.closed_finset S hp
  let I := OrdinaryCentres.finiteIdeal S hc
  let s := blowUpToBase I ≫ projToSpecCoeff k 2
  have delPezzo := (blowupCriterionStatement_proved.{u} k S hp (by omega)).2 position
  have surface : IsSmoothProjectiveIntegralSurface s := delPezzo.1
  have ample : IntrinsicAnticanonicalAmple s :=
    (surface_anticanonical_iff_intrinsic s surface).1 delPezzo.2
  have square : CanonicalSquareIs s (9 - (S.card : ℤ)) :=
    BlowupCriterion.planeBlowup_canonicalSquare k S hc hp
  have degree : 9 - (S.card : ℤ) = d := by rw [card, hr]; omega
  exact ⟨blowUp I, s, surface, ample, degree ▸ square⟩

end DelPezzo
