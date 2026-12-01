import Negativity.DegreeSemanticNormalizedParameterNat
import Negativity.DegreeSemanticNormalizedParameterResidueDegree
import Negativity.FiniteMapDegreeSemanticResidueComp

/-! Local Cartier-parameter degree with ground-field residue weights.
This is the finite normalization formula in natural composition lengths. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

theorem proper_curve_parameter_groundWeightedLength_eq_normalizedFiberSum
    (k : Type u) [Field k]
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C]
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1)
    (U : C.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (x : U) {t : C.presheaf.stalk x.1} (ht : t ≠ 0) :
    let R := C.presheaf.stalk x.1
    let f := normalizeMap C
    letI : Finite {y : f ⁻¹ᵁ U // f y.1 = x.1} :=
      normalizedCurveFiber_finite k C sC hC U x
    letI : Fintype {y : f ⁻¹ᵁ U // f y.1 = x.1} := Fintype.ofFinite _
    (Module.length R (R ⧸ Ideal.span {t})).toNat * sC.residueDegree x.1 =
      ∑ y : {y : f ⁻¹ᵁ U // f y.1 = x.1},
        let N := (normalizeScheme C).presheaf.stalk y.1.1
        let ψ : R →+* N := by
          let g := (f.stalkMap y.1.1).hom
          rw [y.2] at g
          exact g
        (Module.length N (N ⧸ Ideal.span {ψ t})).toNat *
          (f ≫ sC).residueDegree y.1.1 := by
  let R := C.presheaf.stalk x.1
  let f := normalizeMap C
  letI : Finite {y : f ⁻¹ᵁ U // f y.1 = x.1} :=
    normalizedCurveFiber_finite k C sC hC U x
  letI : Fintype {y : f ⁻¹ᵁ U // f y.1 = x.1} := Fintype.ofFinite _
  have hsum := proper_curve_parameter_length_toNat_eq_normalizedFiberSum
    k C sC hC U hU x ht
  dsimp only at hsum ⊢
  rw [hsum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y hy
  have hterm := normalizedParameterWeightedLength_toNat_eq_length_mul_residueDegree
    k C sC hC U hU x y ht
  dsimp only at hterm
  rw [hterm]
  have hcomp := scheme_residueDegree_comp f sC y.1.1
  rw [y.2] at hcomp
  rw [← hcomp]
  ring

end Negativity
