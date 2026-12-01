import Negativity.CartierLocalTriviality
import Mathlib.Topology.KrullDimension

/-! A principal rational function has finite codimension-one support on a
Noetherian integral scheme. This is the first step toward its Weil divisor. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Order

namespace Negativity

universe u

theorem finite_principal_order_support
    (Y : Scheme.{u}) [IsIntegral Y] [IsNoetherian Y]
    (f : Y.functionField) (hf : f ≠ 0) :
    {x : Y | Y.ord f x ≠ 0}.Finite := by
  obtain ⟨U, _, a, hU, ha, hunit⟩ := exists_isUnit_germ_eq Y f hf
  let p : Set Y := (U : Set Y)ᶜ
  have hpclosed : IsClosed p := U.isOpen.isClosed_compl
  letI : QuasiSober p := hpclosed.isClosedEmbedding_subtypeVal.quasiSober
  have hpnon : closure p ≠ Set.univ := by
    rw [hpclosed.closure_eq]
    intro heq
    obtain ⟨x, hx⟩ := hU
    have : x ∈ p := heq ▸ Set.mem_univ x
    exact this hx
  have hfinite : {x ∈ p | coheight x = 1}.Finite :=
    NoetherianSpace.finite_coheight_one_of_closure_ne_univ hpnon
  apply hfinite.subset
  intro x hx
  have hco : coheight x = 1 := by
    by_contra hneq
    exact hx (Y.ord_eq_zero_of_coheight_neq_one hneq f)
  have hp : x ∈ p := by
    intro hxU
    rw [← ha] at hx
    exact hx (Y.ord_of_isUnit hunit hxU)
  exact ⟨hp, hco⟩

theorem finite_principal_order_support_all
    (Y : Scheme.{u}) [IsIntegral Y] [IsNoetherian Y]
    (f : Y.functionField) :
    {x : Y | Y.ord f x ≠ 0}.Finite := by
  by_cases hf : f = 0
  · subst f
    simp
  · exact finite_principal_order_support Y f hf

/-- The principal rational Weil divisor of a rational function, using the
actual codimension-one order and finite-support theorem. -/
def principalQWeilDivisor
    (Y : Scheme.{u}) [IsIntegral Y] [IsNoetherian Y]
    (f : Y.functionField) : QWeilDivisor Y := by
  let D : AlgebraicCycle Y ℚ := {
    toFun := fun x => (Y.ord f x : ℚ)
    supportWithinDomain' := by simp
    supportLocallyFiniteWithinDomain' := by
      intro z _
      refine ⟨Set.univ, Filter.univ_mem, ?_⟩
      apply (finite_principal_order_support_all Y f).subset
      intro x hx
      simpa only [Set.mem_univ, Set.mem_inter_iff, true_and,
        Function.mem_support, Set.mem_ofPred_eq, ne_eq, Int.cast_eq_zero] using hx }
  refine ⟨D, ?_⟩
  intro x hx
  by_contra hco
  have hz : Y.ord f x = 0 := Y.ord_eq_zero_of_coheight_neq_one hco f
  exact hx (by simp [D, hz])

@[simp]
theorem principalQWeilDivisor_apply
    (Y : Scheme.{u}) [IsIntegral Y] [IsNoetherian Y]
    (f : Y.functionField) (x : Y) :
    ((principalQWeilDivisor Y f : QWeilDivisor Y) : AlgebraicCycle Y ℚ) x =
      (Y.ord f x : ℚ) := rfl

@[simp]
theorem principalQWeilDivisor_zero
    (Y : Scheme.{u}) [IsIntegral Y] [IsNoetherian Y] :
    principalQWeilDivisor Y 0 = 0 := by
  ext x
  simp

theorem principalQWeilDivisor_mul
    (Y : Scheme.{u}) [IsIntegral Y] [IsNoetherian Y]
    (f g : Y.functionField) (hf : f ≠ 0) (hg : g ≠ 0) :
    principalQWeilDivisor Y (f * g) =
      principalQWeilDivisor Y f + principalQWeilDivisor Y g := by
  ext x
  simp [Y.ord_mul hf hg]

/-- A globally invertible regular function has zero principal divisor. -/
theorem principalQWeilDivisor_of_globalUnit
    (Y : Scheme.{u}) [IsIntegral Y] [IsNoetherian Y]
    [Nonempty (⊤ : Y.Opens)]
    (a : Γ(Y, ⊤)) (ha : IsUnit a) :
    principalQWeilDivisor Y (Y.germToFunctionField ⊤ a) = 0 := by
  ext x
  simp [Y.ord_of_isUnit ha (Set.mem_univ x)]

@[simp]
theorem principalQWeilDivisor_one
    (Y : Scheme.{u}) [IsIntegral Y] [IsNoetherian Y] :
    principalQWeilDivisor Y 1 = 0 := by
  letI : Nonempty (⊤ : Y.Opens) := ⟨⟨genericPoint Y, Set.mem_univ _⟩⟩
  convert principalQWeilDivisor_of_globalUnit Y (1 : Γ(Y, ⊤)) isUnit_one using 1
  simp

theorem principalQWeilDivisor_inv
    (Y : Scheme.{u}) [IsIntegral Y] [IsNoetherian Y]
    (f : Y.functionField) (hf : f ≠ 0) :
    principalQWeilDivisor Y f⁻¹ = -principalQWeilDivisor Y f := by
  have h := principalQWeilDivisor_mul Y f f⁻¹ hf (inv_ne_zero hf)
  rw [mul_inv_cancel₀ hf, principalQWeilDivisor_one] at h
  exact eq_neg_of_add_eq_zero_right h.symm

end Negativity
