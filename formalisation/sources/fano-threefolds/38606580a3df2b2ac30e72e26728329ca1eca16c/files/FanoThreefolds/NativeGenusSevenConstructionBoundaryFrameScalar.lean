import FanoThreefolds.NativeGenusSevenConstructionSpinFrames

namespace FanoThreefolds.PanelE.GenusSeven.Spinor
variable {R : Type*} [CommRing R]

theorem frame_inverse_scalar (j : Fin 16) (z : Fin 16 → R) :
    (frame j).symm z 0 = if 0 < j.val ∧ j.val ≤ 10 then -(z j) else z j := by
  fin_cases j
  · change z 0 = z 0
    simp only [neg_neg]
  · change -(z 1) = -(z 1)
    simp only [neg_neg]
  · change -(z 2) = -(z 2)
    simp only [neg_neg]
  · change -(z 3) = -(z 3)
    simp only [neg_neg]
  · change -(z 4) = -(z 4)
    simp only [neg_neg]
  · change -(-(-(z 5))) = -(z 5)
    simp only [neg_neg]
  · change -(-(-(z 6))) = -(z 6)
    simp only [neg_neg]
  · change -(-(-(z 7))) = -(z 7)
    simp only [neg_neg]
  · change -(-(-(z 8))) = -(z 8)
    simp only [neg_neg]
  · change -(-(-(z 9))) = -(z 9)
    simp only [neg_neg]
  · change -(-(-(z 10))) = -(z 10)
    simp only [neg_neg]
  · change -(-(-(-(-(-(z 11)))))) = z 11
    simp only [neg_neg]
  · change -(-(-(-(-(-(z 12)))))) = z 12
    simp only [neg_neg]
  · change -(-(-(-(z 13)))) = z 13
    simp only [neg_neg]
  · change -(-(-(-(-(-(z 14)))))) = z 14
    simp only [neg_neg]
  · change -(-(-(-(z 15)))) = z 15
    simp only [neg_neg]

end FanoThreefolds.PanelE.GenusSeven.Spinor
