import Negativity.CechPullback

/-! Multiplicative identities for genuinely regular rational units and
their canonical pullback to the function field of an integral curve. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem IsRegularUnitAt.inv
    {Y : Scheme.{u}} [IsIntegral Y]
    {h : Y.functionField} {x : Y}
    (hh : IsRegularUnitAt h x) : IsRegularUnitAt h⁻¹ x := by
  obtain ⟨U, hx, a, ha, heq⟩ := hh
  letI : Nonempty U := ⟨⟨x, hx⟩⟩
  refine ⟨U, hx, (↑(ha.unit⁻¹) : Γ(Y, U)),
    (ha.unit⁻¹).isUnit, ?_⟩
  change Y.germToFunctionField U (↑(ha.unit⁻¹) : Γ(Y, U)) = h⁻¹
  rw [← heq]
  apply eq_inv_of_mul_eq_one_right
  rw [← map_mul]
  have hm : a * (↑(ha.unit⁻¹) : Γ(Y, U)) = 1 := by
    calc
      a * (↑(ha.unit⁻¹) : Γ(Y, U)) =
          (ha.unit : Γ(Y, U)) * (↑(ha.unit⁻¹) : Γ(Y, U)) :=
        congrArg (· * (↑(ha.unit⁻¹) : Γ(Y, U))) ha.unit_spec.symm
      _ = 1 := Units.mul_inv ha.unit
  rw [hm, map_one]

theorem pullbackRegularUnitAt_one
    {Y C : Scheme.{u}} [IsIntegral Y] [IsIntegral C]
    (i : C ⟶ Y) (c : C)
    (h₁ : IsRegularUnitAt (1 : Y.functionField) (i.base c)) :
    pullbackRegularUnitAt i c 1 h₁ = 1 := by
  have hspec := pullbackRegularUnitAt_spec i c 1 h₁
  have hother : IsPullbackRegularUnitValue i c 1 1 := by
    refine ⟨⊤, Set.mem_univ _, 1, isUnit_one, ?_, ?_⟩
    · letI : Nonempty (⊤ : Y.Opens) := ⟨⟨i.base c, Set.mem_univ _⟩⟩
      simp
    · simp [regularGermImage]
  exact (existsUnique_pullbackRegularUnitValue i c h₁).unique hspec hother

theorem pullbackRegularUnitAt_inv
    {Y C : Scheme.{u}} [IsIntegral Y] [IsIntegral C]
    (i : C ⟶ Y) (c : C)
    (h : Y.functionField) (hh : h ≠ 0)
    (hu : IsRegularUnitAt h (i.base c)) :
    pullbackRegularUnitAt i c h⁻¹ hu.inv =
      (pullbackRegularUnitAt i c h hu)⁻¹ := by
  have hone : IsRegularUnitAt (1 : Y.functionField) (i.base c) := by
    refine ⟨⊤, Set.mem_univ _, 1, isUnit_one, ?_⟩
    letI : Nonempty (⊤ : Y.Opens) := ⟨⟨i.base c, Set.mem_univ _⟩⟩
    simp
  have hprod : IsRegularUnitAt (h * h⁻¹) (i.base c) := by
    rw [mul_inv_cancel₀ hh]
    exact hone
  have hmul := pullbackRegularUnitAt_mul i c h h⁻¹ hu hu.inv hprod
  have hmul' : pullbackRegularUnitAt i c 1 hone =
      pullbackRegularUnitAt i c h hu *
        pullbackRegularUnitAt i c h⁻¹ hu.inv := by
    simpa only [mul_inv_cancel₀ hh] using hmul
  rw [pullbackRegularUnitAt_one i c hone] at hmul'
  have hne := pullbackRegularUnitAt_ne_zero i c h hu
  calc
    pullbackRegularUnitAt i c h⁻¹ hu.inv =
        (pullbackRegularUnitAt i c h hu)⁻¹ *
          (pullbackRegularUnitAt i c h hu *
            pullbackRegularUnitAt i c h⁻¹ hu.inv) := by
              simp [mul_assoc, hne]
    _ = (pullbackRegularUnitAt i c h hu)⁻¹ := by rw [← hmul']; simp

end Negativity
