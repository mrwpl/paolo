import Negativity.SurfaceExceptionalImageClosed

/-! In an integral two-dimensional scheme, a codimension-one point has
closure dimension at most one, and every strict specialization of it is
a closed point. This order-theoretic upper bound needs no catenarity. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem height_le_one_of_coheight_one_dim_two
    {Y : Scheme.{u}} [IsIntegral Y]
    (hY : krullDim Y = 2) (y : Y) (hy : coheight y = 1) :
    height y ≤ 1 := by
  letI : PartialOrder Y := specializationOrder Y
  have hsum : height y + coheight y ≤ (2 : ℕ∞) := by
    have hle : (↑(height y + coheight y) : WithBot ℕ∞) ≤ krullDim Y := by
      rw [krullDim_eq_iSup_height_add_coheight_of_nonempty]
      exact WithBot.coe_le_coe.mpr
        (le_iSup (fun z : Y => height z + coheight z) y)
    rw [hY] at hle
    exact WithBot.coe_le_coe.mp hle
  rw [hy] at hsum
  apply (ENat.add_le_add_iff_right (by norm_num : (1 : ℕ∞) ≠ ⊤)).mp
  calc
    height y + 1 ≤ 2 := hsum
    _ = 1 + 1 := by norm_num

theorem strict_specialization_of_codim_one_is_closed_dim_two
    {Y : Scheme.{u}} [IsIntegral Y]
    (hY : krullDim Y = 2) (y z : Y)
    (hy : coheight y = 1) (hzy : z < y) :
    IsClosed ({z} : Set Y) := by
  letI : PartialOrder Y := specializationOrder Y
  have hheight := height_le_one_of_coheight_one_dim_two hY y hy
  have hstep := height_add_one_le hzy
  have hz : height z = 0 := by
    have hle : height z + 1 ≤ (1 : ℕ∞) := hstep.trans hheight
    have hlezero : height z ≤ (0 : ℕ∞) := by
      apply (ENat.add_le_add_iff_right (by norm_num : (1 : ℕ∞) ≠ ⊤)).mp
      simpa only [zero_add] using hle
    exact le_antisymm hlezero (by positivity)
  have hmin : IsMin z := height_eq_zero.mp hz
  apply closure_eq_iff_isClosed.mp
  rw [closure_singleton_eq_Iic]
  ext w
  constructor
  · intro hw
    exact Set.mem_singleton_iff.mpr (hmin.eq_of_le hw)
  · intro hw
    change w ≤ z
    rw [Set.mem_singleton_iff] at hw
    simpa only [hw] using (le_refl z)

end Negativity
