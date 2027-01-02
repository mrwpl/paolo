import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Perfect

/-! A derivation on the surface field killing a single nonconstant
function on the base curve is vertical. Here characteristic zero is
essential for the last, separability step. -/
universe u
namespace RationalCurves.EveryPoint
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {K L F : Type u} [Field K] [Field L] [Field F] [Algebra K L] [Algebra K F]
    (l : L →+* F) (hl : l.comp (algebraMap K L) = algebraMap K F)
    (D : Derivation K F F)

def baseKernel (hl : l.comp (algebraMap K L) = algebraMap K F) : IntermediateField K L where
  carrier := {x | D (l x) = 0}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change D (l x) = 0 at hx
    change D (l y) = 0 at hy
    change D (l (x+y)) = 0
    rw [map_add,map_add,hx,hy,add_zero]
  mul_mem' := by
    intro x y hx hy
    change D (l x) = 0 at hx
    change D (l y) = 0 at hy
    change D (l (x*y)) = 0
    rw [map_mul,D.leibniz,hx,hy,smul_zero,smul_zero,add_zero]
  algebraMap_mem' x := by
    change D (l (algebraMap K L x)) = 0
    rw [← RingHom.comp_apply,hl,D.map_algebraMap]
  inv_mem' := by
    intro x hx
    change D (l x) = 0 at hx
    change D (l x⁻¹) = 0
    rw [map_inv₀,D.leibniz_inv,hx,smul_zero]

include hl in
theorem vertical_of_parameter [IsAlgClosed K] [CharZero K]
    (ht : Algebra.trdeg K L = 1) (z : L)
    (hn : ∀ c, z ≠ algebraMap K L c)
    (hz : D (l z) = 0) : ∀ y, D (l y) = 0 := by
  let E := baseKernel l D hl
  have h₁ : 1 ≤ Algebra.trdeg K E := by
    apply Cardinal.one_le_iff_ne_zero.mpr
    intro h
    have := trdeg_eq_zero_iff.mp h
    have hm : z ∈ E := hz
    rw [E.eq_bot_of_isAlgClosed_of_isAlgebraic] at hm
    obtain ⟨a,ha⟩ := IntermediateField.mem_bot.mp hm
    exact hn a ha.symm
  have : Algebra.IsAlgebraic E L := by
    apply trdeg_eq_zero_iff.mp
    by_contra h
    have h' := add_le_add h₁ (Cardinal.one_le_iff_ne_zero.mpr h)
    rw [trdeg_add_eq,ht,one_add_one_eq_two] at h'
    exact (by norm_num : ¬ (2 : Cardinal.{u}) ≤ 1) h'
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  have : Algebra.IsSeparable E L := inferInstance
  letI := l.toAlgebra
  letI := (l.comp (algebraMap E L)).toAlgebra
  haveI : IsScalarTower E L F := IsScalarTower.of_algebraMap_eq' rfl
  let z' : L →ₗ[E] F :=
    { toFun := fun x => D (l x)
      map_add' := fun x y => by rw [map_add,map_add]
      map_smul' := fun c x => by
        have hc : D (l (algebraMap E L c)) = 0 := c.2
        rw [Algebra.smul_def,map_mul,D.leibniz,hc,smul_zero,add_zero,smul_eq_mul,Algebra.smul_def]
        rfl }
  let d := Derivation.mk' z' (fun x y => by
    change D (l (x*y)) = l x * D (l y) + l y * D (l x)
    rw [map_mul,D.leibniz,smul_eq_mul,smul_eq_mul])
  intro y
  have eq := d.map_aeval (minpoly E y) y
  rw [minpoly.aeval,map_zero,Algebra.smul_def] at eq
  have hne := (Algebra.IsSeparable.isSeparable E y).aeval_derivative_ne_zero (minpoly.aeval E y)
  exact (mul_eq_zero.mp eq.symm).resolve_left ((map_ne_zero_iff _ l.injective).mpr hne)

end
end RationalCurves.EveryPoint
