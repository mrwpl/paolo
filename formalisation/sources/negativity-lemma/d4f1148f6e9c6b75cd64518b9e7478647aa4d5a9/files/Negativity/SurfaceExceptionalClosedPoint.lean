import Negativity.SurfaceExceptionalGenericFiber

/-! In a two-dimensional integral scheme, every point which is neither
generic nor closed has codimension one. Combined with birational generic
fiber uniqueness, this identifies an exceptional prime's image as closed. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem coheight_eq_one_of_nongeneric_nonclosed_dim_two
    {X : Scheme.{u}} [IsIntegral X]
    (hX : krullDim X = 2) (x : X)
    (hng : x ≠ genericPoint X)
    (hnc : ¬ IsClosed ({x} : Set X)) :
    coheight x = 1 := by
  letI : PartialOrder X := specializationOrder X
  have hnmin : ¬ IsMin x := by
    intro hm
    apply hnc
    apply closure_eq_iff_isClosed.mp
    rw [closure_singleton_eq_Iic]
    ext z
    constructor
    · intro hz
      exact Set.mem_singleton_iff.mpr (hm.eq_of_le hz)
    · intro hz
      rw [Set.mem_singleton_iff] at hz
      change z ≤ x
      simpa only [hz] using (le_refl x)
  have hnmax : ¬ IsMax x := not_isMax_iff_ne_top.mpr hng
  have hheight : (1 : ℕ∞) ≤ height x :=
    Order.one_le_iff_ne_zero.mpr (height_ne_zero.mpr hnmin)
  have hcoheight : (1 : ℕ∞) ≤ coheight x :=
    Order.one_le_iff_ne_zero.mpr (coheight_ne_zero.mpr hnmax)
  have hsum : height x + coheight x ≤ (2 : ℕ∞) := by
    have hle : (↑(height x + coheight x) : WithBot ℕ∞) ≤ krullDim X := by
      rw [krullDim_eq_iSup_height_add_coheight_of_nonempty]
      exact WithBot.coe_le_coe.mpr (le_iSup (fun z : X => height z + coheight z) x)
    rw [hX] at hle
    exact WithBot.coe_le_coe.mp hle
  have hupper : coheight x ≤ (1 : ℕ∞) := by
    apply (ENat.add_le_add_iff_left (by norm_num : (1 : ℕ∞) ≠ ⊤)).mp
    calc
      1 + coheight x ≤ height x + coheight x := by
        simpa [add_comm] using add_le_add_right hheight (coheight x)
      _ ≤ 2 := hsum
      _ = 1 + 1 := by norm_num
  exact le_antisymm hupper hcoheight

end Negativity
