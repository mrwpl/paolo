import DelPezzo.CastelnuovoAnticanonicalMembers
import DelPezzo.BicanonicalVanishing

open AlgebraicGeometry TopologicalSpace
open MMP.Mori (Divisor)

universe u

namespace DelPezzo.CastelnuovoSurface

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] (A : CastelnuovoSurface k)
variable [AlgebraicGeometry.IsProjectiveVariety k A.s] [Smooth A.s]
  [IsLocallyNoetherian A.X] [IsNormal A.X] [CompactSpace A.X]

/-- The two exceptional intersection numbers give Euler characteristic one.
The complementary divisor has negative intersection with the ample anticanonical
class, so Riemann–Roch supplies an effective representative of the given class. -/
theorem exists_effective_of_exceptional_numbers (K : Divisor A.X) (hK : A.IsCanonical K)
    (c : (-K).IsCartier) (amp : (-K).IsAmple c) (D : Divisor A.X)
    (hDD : A.divisorPair D D = -1) (hDK : A.divisorPair D K = -1) :
    ∃ Z : Divisor A.X, 0 ≤ Z ∧ Z.LinearlyEquivalent D := by
  letI : MMP.Mori.IsVariety k A.s := A.surface.1.toIsVariety
  letI := Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k A.s
  let sm := (MMP.Mori.isSmoothScheme_iff A.s).2 A.surface.2.1
  let cart := MMP.Threefold.Resolution.isCartier_of_isSmoothScheme sm
  have square : CanonicalSquareIs A.s (A.divisorPair K K) :=
    (canonicalSquareIs_iff_divisor A.s sm A.surface.2.2 hK (cart K) _).2 rfl
  have pos := canonicalSquareIs_pos_of_anticanonical A.s sm A.surface.2.2 ⟨K, hK, c, amp⟩ square
  have negative : A.divisorPair (K - D) (-K) < 0 := by
    rw [A.divisorPair_neg_right, A.divisorPair_sub_left, hDK]
    omega
  have vanish : Subsingleton (A.divisorSections (K - D)) :=
    divisorialSections_subsingleton_of_negative_pair A.s sm A.surface.2.2
      (K - D) (-K) (cart _) c amp negative
  have rr := A.two_mul_divisorEuler K hK D
  rw [hDD, hDK, A.euler_structure_eq_one K hK] at rr
  exact A.exists_effective_member_of_euler_pos K hK D (by omega) vanish

end DelPezzo.CastelnuovoSurface
