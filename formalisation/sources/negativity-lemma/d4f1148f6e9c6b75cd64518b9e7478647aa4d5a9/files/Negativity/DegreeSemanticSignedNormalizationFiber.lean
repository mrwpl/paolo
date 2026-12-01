import Negativity.DegreeSemanticSignedLocalLength

/-! Signed local Cartier degree on a singular curve equals the sum of
signed principal-quotient lengths on its actual finite normalization fiber. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Order

namespace Negativity

universe u

/-- Actual principal-quotient length at a normalization point above `x`,
using the pulled stalk parameter. -/
noncomputable def normalizedLocalParameterLengthNat
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C]
    (U : C.Opens) (x : U)
    (y : {y : normalizeMap C ⁻¹ᵁ U // (normalizeMap C) y.1 = x.1})
    (t : C.presheaf.stalk x.1) : ℕ := by
  let f := normalizeMap C
  let R := C.presheaf.stalk x.1
  let N := (normalizeScheme C).presheaf.stalk y.1.1
  let ψ : R →+* N := by
    let g := (f.stalkMap y.1.1).hom
    rw [y.2] at g
    exact g
  exact (Module.length N (N ⧸ Ideal.span {ψ t})).toNat

theorem proper_curve_stalk_fraction_groundWeight_eq_normalizedFiberSum
    (k : Type u) [Field k]
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C]
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1)
    (U : C.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (x : U) (hx : coheight x.1 = 1)
    (a b : C.presheaf.stalk x.1) (ha : a ≠ 0) (hb : b ≠ 0) :
    letI : IsLocallyNoetherian C :=
      LocallyOfFiniteType.isLocallyNoetherian sC
    let f := normalizeMap C
    letI : Finite {y : f ⁻¹ᵁ U // f y.1 = x.1} :=
      normalizedCurveFiber_finite k C sC hC U x
    letI : Fintype {y : f ⁻¹ᵁ U // f y.1 = x.1} := Fintype.ofFinite _
    (C.ord ((algebraMap (C.presheaf.stalk x.1) C.functionField a) /
      (algebraMap (C.presheaf.stalk x.1) C.functionField b)) x.1 : ℤ) *
      (sC.residueDegree x.1 : ℤ) =
      ∑ y : {y : f ⁻¹ᵁ U // f y.1 = x.1},
        ((normalizedLocalParameterLengthNat C U x y a : ℤ) -
          (normalizedLocalParameterLengthNat C U x y b : ℤ)) *
          ((f ≫ sC).residueDegree y.1.1 : ℤ) := by
  let f := normalizeMap C
  letI : Finite {y : f ⁻¹ᵁ U // f y.1 = x.1} :=
    normalizedCurveFiber_finite k C sC hC U x
  letI : Fintype {y : f ⁻¹ᵁ U // f y.1 = x.1} := Fintype.ofFinite _
  let R := C.presheaf.stalk x.1
  letI : IsLocallyNoetherian C :=
    LocallyOfFiniteType.isLocallyNoetherian sC
  have hord := schemeOrd_stalk_fraction_eq_length_sub C x.1 hx a b ha hb
  have haNat := proper_curve_parameter_groundWeightedLength_eq_normalizedFiberSum
    k C sC hC U hU x ha
  have hbNat := proper_curve_parameter_groundWeightedLength_eq_normalizedFiberSum
    k C sC hC U hU x hb
  dsimp only at haNat hbNat ⊢
  change (Module.length R (R ⧸ Ideal.span {a})).toNat * sC.residueDegree x.1 =
      ∑ y : {y : f ⁻¹ᵁ U // f y.1 = x.1},
        normalizedLocalParameterLengthNat C U x y a *
          (f ≫ sC).residueDegree y.1.1 at haNat
  change (Module.length R (R ⧸ Ideal.span {b})).toNat * sC.residueDegree x.1 =
      ∑ y : {y : f ⁻¹ᵁ U // f y.1 = x.1},
        normalizedLocalParameterLengthNat C U x y b *
          (f ≫ sC).residueDegree y.1.1 at hbNat
  have haZ := congrArg (fun n : ℕ => (n : ℤ)) haNat
  have hbZ := congrArg (fun n : ℕ => (n : ℤ)) hbNat
  simp only [Nat.cast_mul, Nat.cast_sum] at haZ hbZ
  rw [hord]
  rw [sub_mul]
  rw [haZ, hbZ]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro y hy
  ring

end Negativity
