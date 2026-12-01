import Negativity.DivisorSheaf

/-!
The local fractional ideal underlying `O(D)` on a chart where `D = div(g)`.
It is the rank-one `O(U)`-submodule `O(U) · g⁻¹` of the function field.
The global sheaf and the comparison on overlapping charts still require
proof that equal valuation data on a normal scheme give a regular unit.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

/-- Local fractional ideal attached to a nonzero rational equation `g`.
For `D = div(g)` on `U`, this is `O(D)(U)` on that chart. -/
def localFractionalIdeal {Y : Scheme.{u}} [IsIntegral Y]
    (U : Y.Opens) [Nonempty U] (g : Y.functionField) :
    Submodule Γ(Y, U) Y.functionField :=
  Submodule.span Γ(Y, U) {g⁻¹}

/-- A local trivialization is multiplication by the inverse equation. -/
def localFractionalIdealMap {Y : Scheme.{u}} [IsIntegral Y]
    (U : Y.Opens) [Nonempty U] (g : Y.functionField) :
    Γ(Y, U) →ₗ[Γ(Y, U)] localFractionalIdeal U g where
  toFun a := ⟨a • g⁻¹, Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_singleton _))⟩
  map_add' a b := by
    apply Subtype.ext
    simp [add_smul]
  map_smul' a b := by
    apply Subtype.ext
    simp [smul_smul]

/-- Every element of the fractional ideal is obtained from a regular
function by the local trivialization. -/
theorem localFractionalIdealMap_surjective {Y : Scheme.{u}} [IsIntegral Y]
    (U : Y.Opens) [Nonempty U] (g : Y.functionField) :
    Function.Surjective (localFractionalIdealMap U g) := by
  intro b
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp b.property
  refine ⟨a, ?_⟩
  apply Subtype.ext
  exact ha

/-- The local trivialization is injective for a nonzero equation. -/
theorem localFractionalIdealMap_injective {Y : Scheme.{u}} [IsIntegral Y]
    (U : Y.Opens) [Nonempty U] {g : Y.functionField} (hg : g ≠ 0) :
    Function.Injective (localFractionalIdealMap U g) := by
  intro a b h
  have h' : a • g⁻¹ = b • g⁻¹ := congrArg Subtype.val h
  simp only [Algebra.smul_def] at h'
  apply Y.germToFunctionField_injective U
  exact mul_right_cancel₀ (inv_ne_zero hg) h'

/-- The rank-one local fractional ideal is linearly equivalent to `O(U)`.
The nonzero assumption is automatic for a Cartier equation. -/
def localFractionalIdealEquiv {Y : Scheme.{u}} [IsIntegral Y]
    (U : Y.Opens) [Nonempty U] {g : Y.functionField} (hg : g ≠ 0) :
    Γ(Y, U) ≃ₗ[Γ(Y, U)] localFractionalIdeal U g :=
  LinearEquiv.ofBijective (localFractionalIdealMap U g)
    ⟨localFractionalIdealMap_injective U hg,
      localFractionalIdealMap_surjective U g⟩

/-- A change of rational equation by a regular unit leaves the local
fractional ideal unchanged. This is the local independence needed to glue
the associated invertible sheaf. -/
theorem localFractionalIdeal_eq_of_unit {Y : Scheme.{u}} [IsIntegral Y]
    (U : Y.Opens) [Nonempty U] (g h : Y.functionField)
    (v : Γ(Y, U)ˣ) (hv : v • g⁻¹ = h⁻¹) :
    localFractionalIdeal U g = localFractionalIdeal U h := by
  unfold localFractionalIdeal
  rw [← hv]
  exact (Submodule.span_singleton_group_smul_eq Γ(Y, U) v g⁻¹).symm

end Negativity
