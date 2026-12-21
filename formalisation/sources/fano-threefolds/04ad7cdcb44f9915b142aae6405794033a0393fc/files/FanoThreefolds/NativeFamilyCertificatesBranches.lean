import FanoThreefolds.NativeFamilyCertificatesTarget
import FanoThreefolds.NativeConnectedFamiliesProof
import FanoThreefolds.NativeDeformationDistinctLabelsProof

open FanoThreefolds.PanelF.API20261208
open FanoThreefolds.PanelF.Claude20261208
open FanoThreefolds.PanelF.ConnectedFamilies

universe u
namespace FanoThreefolds.PanelF.FamilyCertificates

/-- The geometric predicate attached to each index and degree. For index
one the degree is the anticanonical cube, so genus g occurs at 2g − 2.
Each entry uses all the presentations in the connectedness theorem. -/
def SuppliedAt (k : Type u) [Field k] (a : ℤ × ℤ) : SchemeOverField k → Prop :=
  if a = (4, 1) then ProjectiveModel
  else if a = (3, 2) then QuadricModel
  else if a = (2, 1) then DegreeOne
  else if a = (2, 2) then DegreeTwo
  else if a = (2, 3) then DegreeThree
  else if a = (2, 4) then DegreeFour
  else if a = (2, 5) then DegreeFive
  else if a = (1, 2) then GenusTwo
  else if a = (1, 4) then GenusThree
  else if a = (1, 6) then GenusFour
  else if a = (1, 8) then GenusFive
  else if a = (1, 10) then GenusSix
  else if a = (1, 12) then GenusSeven
  else if a = (1, 14) then GenusEight
  else if a = (1, 16) then GenusNine
  else if a = (1, 18) then GenusTen
  else if a = (1, 22) then GenusTwelve
  else fun _ => False

set_option maxHeartbeats 1800000 in
/-- The numerical assertions and the geometric comparison concern the
same supplied branch. -/
theorem branchAt (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    {a : ℤ × ℤ} (ha : a ∈ rankOneKeys) : Branch k a.1 a.2 (SuppliedAt k a) := by
  obtain ⟨p, q, d1, d2, d3, d4, d5, g2, g3, g4, g5, g6, g7, g8, g9, g10, g12⟩ :=
    connectedFamiliesStatement_proved.2 k
  simp only [rankOneKeys, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p
  · exact q
  · exact d1
  · exact d2
  · exact d3
  · exact d4
  · exact d5
  · exact g2
  · exact g3
  · exact g4
  · exact g5
  · exact g6
  · exact g7
  · exact g8
  · exact g9
  · exact g10
  · exact g12

variable {k : Type u} [Field k] {X : SchemeOverField k} {a b : ℤ × ℤ}

/-- This comparison does not require either pair to belong to the list. -/
theorem key_unique (ha : HasNumericalLabel X 1 a.1 a.2)
    (hb : HasNumericalLabel X 1 b.1 b.2) : a = b :=
  congrArg (fun t : ℕ∞ × (ℤ × ℤ) => t.2) (hasNumericalLabel_unique ha hb)

theorem memberAt_of_supplied [IsAlgClosed k] [CharZero k]
    (ha : a ∈ rankOneKeys) (h : SuppliedAt k a X) : MemberAt X a :=
  ((branchAt k ha).2.1 X h).2

end FanoThreefolds.PanelF.FamilyCertificates
