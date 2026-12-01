import Negativity.DegreeSemanticGeometricAllParameters
import Negativity.DegreeSemanticParameterFiniteLength

/-! Every actual normalized local contribution in the singular parameter
formula is a finite extended natural number. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

theorem normalizedParameterWeightedLength_ne_top
    (k : Type u) [Field k]
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C]
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1)
    (U : C.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (x : U)
    (y : {y : normalizeMap C ⁻¹ᵁ U // (normalizeMap C) y.1 = x.1})
    {t : C.presheaf.stalk x.1} (ht : t ≠ 0) :
    normalizedParameterWeightedLength C U x y t ≠ ⊤ := by
  let R := C.presheaf.stalk x.1
  letI : IsNoetherianRing R := proper_curve_stalk_noetherian k C sC x.1
  letI : Ring.KrullDimLE 1 R := curve_stalk_krullDimLE_one C hC x.1
  letI : Finite {y : normalizeMap C ⁻¹ᵁ U // (normalizeMap C) y.1 = x.1} :=
    normalizedCurveFiber_finite k C sC hC U x
  letI : Fintype {y : normalizeMap C ⁻¹ᵁ U // (normalizeMap C) y.1 = x.1} :=
    Fintype.ofFinite _
  have hsum := proper_curve_parameter_length_eq_normalizedFiberSum_of_ne_zero
    k C sC hC U hU x ht
  have hfinite : Module.length R (R ⧸ Ideal.span {t}) ≠ ⊤ :=
    nonzeroParameter_quotient_length_ne_top R ht
  have hle : normalizedParameterWeightedLength C U x y t ≤
      ∑ z : {z : normalizeMap C ⁻¹ᵁ U // (normalizeMap C) z.1 = x.1},
        normalizedParameterWeightedLength C U x z t :=
    Finset.single_le_sum (f := fun z => normalizedParameterWeightedLength C U x z t)
      (fun _ _ => bot_le) (Finset.mem_univ y)
  dsimp only at hsum
  rw [← hsum] at hle
  exact ne_top_of_le_ne_top hfinite hle

end Negativity
