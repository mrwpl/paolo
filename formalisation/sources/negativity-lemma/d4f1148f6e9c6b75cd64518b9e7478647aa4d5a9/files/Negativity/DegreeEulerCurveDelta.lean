import Negativity.DegreeEulerCurvePrerequisites
import StacksFrontier.AlgebraicGeometry.Chow.Degrees.ZeroCycleDegree
import StacksFrontier.AlgebraicGeometry.Chow.Setup.JacobsonDimension

/-! A proper integral curve over an arbitrary field has Chow delta-dimension
one. This is the curve case of the pinned Stacks proof, using only its
Jacobson-dimension prerequisites. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow

namespace Negativity

universe u

theorem properIntegralCurve_delta_eq_one
    {k : Type u} [Field k] {C : Scheme.{u}} [IsIntegral C]
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1) :
    schemeDeltaDimension (fieldChowSituation k) sC = ((1 : ℤ) : EInt) := by
  letI : LocallyOfFiniteType sC := inferInstance
  letI : JacobsonSpace (fieldChowSituation k).S :=
    inferInstanceAs (JacobsonSpace (Spec (.of k)))
  have hdim : topologicalKrullDim C = (1 : WithBot ℕ∞) :=
    properIntegralCurve_topologicalKrullDim_eq_one sC hC
  have hgen : IsGenericPoint (genericPoint C) (Set.univ : Set C) :=
    (IrreducibleSpace.isIrreducible_univ C).isGenericPoint_genericPoint isClosed_univ
  have htop := topologicalKrullDim_eq_relativeDimension_toNat (fieldChowSituation k)
    (fun _ _ ↦ rfl) sC (𝟙 C) (genericPoint C) hgen
  have hnonneg := relativeDimension_nonneg (fieldChowSituation k)
    (fun _ _ ↦ rfl) sC (((𝟙 C) : C ⟶ C).base (genericPoint C))
  rw [hdim] at htop
  have hnat : (relativeDimension (fieldChowSituation k).dimensionFunction sC
      (((𝟙 C) : C ⟶ C).base (genericPoint C))).toNat = 1 := by
    exact_mod_cast htop.symm
  have hid : ((𝟙 C) : C ⟶ C).base (genericPoint C) = genericPoint C := rfl
  rw [hid] at hnat hnonneg
  have hrel : relativeDimension (fieldChowSituation k).dimensionFunction sC
      (genericPoint C) = (1 : ℤ) := by
    omega
  rw [schemeDeltaDimension_eq_genericPoint, hrel]

end Negativity
