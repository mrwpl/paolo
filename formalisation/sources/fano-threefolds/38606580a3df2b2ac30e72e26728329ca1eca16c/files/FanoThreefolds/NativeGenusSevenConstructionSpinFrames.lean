import FanoThreefolds.NativeGenusSevenConstructionCartanValues

namespace FanoThreefolds.PanelE.GenusSeven.Spinor

variable {R : Type*} [CommRing R]

/-- The four even hyperbolic interchanges (0,j), in the signed half-spin basis. -/
def interchange (g : Fin 4) (z : Fin 16 → R) : Fin 16 → R :=
  ![![z 1, -z 0, -z 5, -z 6, -z 7, z 2, z 3, z 4, z 15, -z 14, z 13, -z 12, z 11, -z 10, z 9, -z 8],
    ![z 2, z 5, -z 0, -z 8, -z 9, -z 1, -z 15, z 14, z 3, z 4, -z 12, -z 13, z 10, z 11, -z 7, z 6],
    ![z 3, z 6, z 8, -z 0, -z 10, z 15, -z 1, -z 13, -z 2, z 12, z 4, -z 14, -z 9, z 7, z 11, -z 5],
    ![z 4, z 7, z 9, z 10, -z 0, -z 14, z 13, -z 1, -z 12, -z 2, -z 3, -z 15, z 8, -z 6, z 5, z 11]] g

/-- Action of the same changes of frame on the ten-dimensional space of equations. -/
def equationInterchange (g : Fin 4) (b : Fin 10 → R) : Fin 10 → R :=
  ![![-b 5, -b 6, b 2, b 3, b 4, -b 0, -b 1, b 7, b 8, b 9],
    ![-b 5, b 1, -b 7, b 3, b 4, -b 0, b 6, -b 2, b 8, b 9],
    ![-b 5, b 1, b 2, -b 8, b 4, -b 0, b 6, b 7, -b 3, b 9],
    ![-b 5, b 1, b 2, b 3, -b 9, -b 0, b 6, b 7, b 8, -b 4]] g

set_option maxHeartbeats 1500000 in
theorem cartanValue_interchange (g : Fin 4) (z : Fin 16 → R) :
    cartanValue (interchange g z) = equationInterchange g (cartanValue z) := by
  funext i
  fin_cases g <;> fin_cases i <;> simp [cartanValue, interchange, equationInterchange] <;> ring

theorem interchange_interchange (g : Fin 4) (z : Fin 16 → R) :
    interchange g (interchange g z) = -z := by
  funext i
  fin_cases g <;> fin_cases i <;> simp [interchange]

theorem interchange_neg (g : Fin 4) (z : Fin 16 → R) :
    interchange g (-z) = -interchange g z := by
  funext i
  fin_cases g <;> fin_cases i <;> simp [interchange]

theorem cartanValue_neg (z : Fin 16 → R) : cartanValue (-z) = cartanValue z := by
  funext i
  fin_cases i <;> simp [cartanValue]

private theorem equationInterchange_zero (g : Fin 4) :
    equationInterchange g (0 : Fin 10 → R) = 0 := by
  funext i
  fin_cases g <;> fin_cases i <;> simp [equationInterchange]

def interchangeEquiv (g : Fin 4) : (Fin 16 → R) ≃ (Fin 16 → R) where
  toFun := interchange g
  invFun := fun z => -(interchange g z)
  left_inv z := by
    change -(interchange g (interchange g z)) = z
    rw [interchange_interchange, neg_neg]
  right_inv z := by
    change interchange g (-(interchange g z)) = z
    rw [interchange_neg, interchange_interchange, neg_neg]

private theorem interchange_preserves (g : Fin 4) (z : Fin 16 → R) :
    cartanValue (interchange g z) = 0 ↔ cartanValue z = 0 := by
  have forward (b : Fin 16 → R) (h : cartanValue b = 0) :
      cartanValue (interchange g b) = 0 := by
    rw [cartanValue_interchange, h, equationInterchange_zero]
  exact ⟨fun h => by simpa only [interchange_interchange, cartanValue_neg] using forward _ h,
    forward _⟩

private def wordEquiv : List (Fin 4) → ((Fin 16 → R) ≃ (Fin 16 → R))
  | [] => Equiv.refl _
  | g :: gs => (wordEquiv gs).trans (interchangeEquiv g)

private theorem word_preserves (w : List (Fin 4)) (z : Fin 16 → R) :
    cartanValue (wordEquiv w z) = 0 ↔ cartanValue z = 0 := by
  induction w with
  | nil => rfl
  | cons g gs ih => exact (interchange_preserves g (wordEquiv gs z)).trans ih

private def pivotWord : Fin 16 → List (Fin 4) :=
  ![[], [0], [1], [2], [3], [0,1], [0,2], [0,3], [1,2], [1,3], [2,3], [0,1,2,3], [1,2,3], [0,2,3], [0,1,3], [0,1,2]]

private def negateAt : Fin 16 → Bool := ![false,false,false,false,false,false,false,false,false,false,false,false,true,false,true,false]

private def signEquiv (b : Bool) : (Fin 16 → R) ≃ (Fin 16 → R) :=
  if b then
    { toFun := Neg.neg, invFun := Neg.neg, left_inv := neg_neg, right_inv := neg_neg }
  else Equiv.refl _

/-- A signed coordinate change maps each of the sixteen pivot charts to the scalar chart. -/
def frame (j : Fin 16) : (Fin 16 → R) ≃ (Fin 16 → R) :=
  (wordEquiv (pivotWord j)).trans (signEquiv (negateAt j))

theorem frame_scalar (j : Fin 16) (z : Fin 16 → R) : frame j z 0 = z j := by
  fin_cases j <;> simp [frame, pivotWord, negateAt, signEquiv, wordEquiv, interchangeEquiv,
    interchange, Equiv.trans_apply]

theorem frame_preserves (j : Fin 16) (z : Fin 16 → R) :
    cartanValue (frame j z) = 0 ↔ cartanValue z = 0 := by
  unfold frame
  rw [Equiv.trans_apply]
  unfold signEquiv
  split <;> simpa [cartanValue_neg] using word_preserves (pivotWord j) z

theorem frame_map {S : Type*} [CommRing S] (κ : R →+* S) (j : Fin 16) (z : Fin 16 → R) :
    κ ∘ (frame j z) = frame j (κ ∘ z) := by
  have sw (g : Fin 4) (b : Fin 16 → R) : κ ∘ interchange g b = interchange g (κ ∘ b) := by
    funext i
    fin_cases g <;> fin_cases i <;> simp [interchange]
  have wd (w : List (Fin 4)) : κ ∘ (wordEquiv w z) = wordEquiv w (κ ∘ z) := by
    induction w with
    | nil => rfl
    | cons g gs ih => exact (sw g (wordEquiv gs z)).trans (congrArg (interchange g) ih)
  have t := wd (pivotWord j)
  unfold frame
  simp only [Equiv.trans_apply]
  unfold signEquiv
  split
  · funext i
    exact (map_neg κ _).trans (congrArg Neg.neg (congrFun t i))
  · exact t

theorem frame_symm_map {S : Type*} [CommRing S] (κ : R →+* S) (j : Fin 16) (z : Fin 16 → R) :
    κ ∘ ((frame j).symm z) = (frame j).symm (κ ∘ z) := by
  apply (frame j).injective
  rw [Equiv.apply_symm_apply, ← frame_map, Equiv.apply_symm_apply]

/-- The affine graph coordinates for chart j, in the original half-spin basis. -/
def chartVector (j : Fin 16) (a : Fin 10 → R) : Fin 16 → R :=
  (frame j).symm (graphVector a)

theorem chartVector_pivot (j : Fin 16) (a : Fin 10 → R) : chartVector j a j = 1 :=
  (frame_scalar j (chartVector j a)).symm.trans
    (congrArg (fun z : Fin 16 → R => z 0) ((frame j).apply_symm_apply (graphVector a)))

theorem chartVector_valid (j : Fin 16) (a : Fin 10 → R) :
    cartanValue (chartVector j a) = 0 := by
  apply (frame_preserves j _).mp
  rw [chartVector, Equiv.apply_symm_apply]
  exact funext (graphVector_vanishes a)

theorem chartVector_recover (j : Fin 16) (z : Fin 16 → R) (pivot : z j = 1)
    (hz : cartanValue z = 0) :
    chartVector j (alternatingPart (frame j z)) = z := by
  apply (frame j).injective
  rw [chartVector, Equiv.apply_symm_apply]
  exact ((normalized_iff ((frame_scalar j z).trans pivot)).mp
    (fun i => congrFun ((frame_preserves j z).mpr hz) i)).symm

end FanoThreefolds.PanelE.GenusSeven.Spinor
