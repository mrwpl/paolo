import Negativity.DegreeAssociatedEmpty
import StacksFrontier.AlgebraicGeometry.Chow.MeromorphicOrder.Stalk

/-! The Cartier chart frame is an actual stalk basis of the associated sheaf. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

theorem CartierPresentation.associatedChart_basisAt
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (y : Y) (z : Y) (hz : z ∈ P.chart y) :
    Stacks.Divisors.IsStalkBasis P.associatedModuleSheaf z
      (P.associatedModuleSheaf.presheaf.germ (P.chart y) z hz
        (P.associatedChartSectionsEquivAll y le_rfl 1)) := by
  let e : Γ(Y, P.chart y) ≃ₗ[Γ(Y, P.chart y)]
      Γ(P.associatedModuleSheaf, P.chart y) :=
    P.associatedChartSectionsEquivAll y le_rfl
  apply Stacks.Divisors.isStalkBasis_germ_of_bijective_smul
    (L := P.associatedModuleSheaf) (e 1) ?_ z hz
  intro V hV
  let eV : Γ(Y, V) ≃ₗ[Γ(Y, V)] Γ(P.associatedModuleSheaf, V) :=
    P.associatedChartSectionsEquivAll y hV
  have hframe : P.associatedModuleSheaf.presheaf.map (homOfLE hV).op (e 1) =
      eV 1 := by
    change P.associatedModuleSheaf.presheaf.map (homOfLE hV).op
      (P.associatedChartSectionsEquivAll y le_rfl 1) =
      P.associatedChartSectionsEquivAll y hV 1
    simpa using P.associatedChartSectionsEquivAll_restrict y (homOfLE hV)
      le_rfl (1 : Γ(Y, P.chart y))
  have he : ∀ r : Γ(Y, V),
      eV.symm (r • P.associatedModuleSheaf.presheaf.map (homOfLE hV).op (e 1)) = r := by
    intro r
    rw [hframe, ← eV.map_smul, smul_eq_mul, mul_one, eV.symm_apply_apply]
  constructor
  · intro r s hrs
    have := congrArg eV.symm hrs
    simpa only [he] using this
  · intro m
    refine ⟨eV.symm m, ?_⟩
    apply eV.symm.injective
    rw [he]

end Negativity
