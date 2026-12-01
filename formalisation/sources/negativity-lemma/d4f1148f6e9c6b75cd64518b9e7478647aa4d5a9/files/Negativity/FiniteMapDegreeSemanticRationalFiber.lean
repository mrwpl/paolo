import Negativity.FiniteMapDegreeSemanticArbitraryLocal
import Negativity.FiniteMapDegreeSemanticFiberCodim
import Negativity.FiniteMapDegreeSemanticGeometricFiber
import Negativity.FiniteMapDegreeSemanticFieldRankEquality

/-! Weighted signed divisor coefficient over one target closed point:
the source may be singular and the generic extension inseparable. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem finiteDominant_normalCurve_rationalFiber_scalar
    {C B : Scheme.{u}} [IsIntegral C] [IsIntegral B]
    [IsLocallyNoetherian C] [IsNoetherian B]
    (f : C ⟶ B) [IsFinite f]
    (hC : Order.krullDim C = 1)
    (hB : Order.krullDim B = 1)
    (hnormal : ∀ y : B, IsIntegrallyClosed (B.presheaf.stalk y))
    (hmap : f.base (genericPoint C) = genericPoint B)
    (U : B.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (y : U) [hpmax : ((hU.primeIdealOf y).asIdeal).IsMaximal]
    (hy : coheight y.1 = 1)
    (h : B.functionField) (hh : h ≠ 0) :
    let V := f ⁻¹ᵁ U
    let hV : IsAffineOpen V := hU.preimage f
    let R := Γ(B, U)
    let S := Γ(C, V)
    letI : Algebra R S := (f.appLE U V le_rfl).hom.toAlgebra
    letI : Module.Finite R S :=
      (RingHom.finite_algebraMap).mp (by
        change (f.appLE U V le_rfl).hom.Finite
        rw [Scheme.Hom.appLE_eq_app]
        exact f.finite_app U hU)
    letI : Algebra B.functionField C.functionField :=
      dominantFunctionFieldAlgebra f hmap
    let p := (hU.primeIdealOf y).asIdeal
    let E := affineChart_primesOverEquivFiber f U hU V hV le_rfl y
    letI : Fintype (p.primesOver S) :=
      (Algebra.QuasiFinite.finite_primesOver (S := S) p).fintype
    letI : Fintype {x : V // f x.1 = y.1} := Fintype.ofEquiv _ E
    ∑ x : {x : V // f x.1 = y.1},
      (C.ord (dominantFunctionFieldHom f hmap h) x.1.1 : ℚ) *
        (f.residueDegree x.1.1 : ℚ) =
      (Module.finrank B.functionField C.functionField : ℚ) *
        (B.ord h y.1 : ℚ) := by
  let V := f ⁻¹ᵁ U
  let hV : IsAffineOpen V := hU.preimage f
  let R := Γ(B, U)
  let S := Γ(C, V)
  letI : Algebra R S := (f.appLE U V le_rfl).hom.toAlgebra
  letI : Module.Finite R S :=
    (RingHom.finite_algebraMap).mp (by
      change (f.appLE U V le_rfl).hom.Finite
      rw [Scheme.Hom.appLE_eq_app]
      exact f.finite_app U hU)
  letI : Algebra B.functionField C.functionField :=
    dominantFunctionFieldAlgebra f hmap
  let p : Ideal R := (hU.primeIdealOf y).asIdeal
  let E := affineChart_primesOverEquivFiber f U hU V hV le_rfl y
  letI : Fintype (p.primesOver S) :=
    (Algebra.QuasiFinite.finite_primesOver (S := S) p).fintype
  letI : Fintype {x : V // f x.1 = y.1} := Fintype.ofEquiv _ E
  have hsum := finiteDominant_normalCurve_geometricFiber_scalar
    f hB hnormal hmap U hU y (B.ord h y.1 : ℚ)
  change (∑ x : {x : V // f x.1 = y.1},
    ((hV.primeIdealOf x.1).asIdeal.ramificationIdx R : ℚ) *
      (B.ord h y.1 : ℚ) * (f.residueDegree x.1.1 : ℚ)) =
        (Module.finrank R S : ℚ) * (B.ord h y.1 : ℚ) at hsum
  have hgen : genericPoint B ∈ U :=
    ((genericPoint_spec B).mem_open_set_iff U.isOpen).mpr
      (by simpa using (show U.carrier.Nonempty from
        let ⟨z⟩ := ‹Nonempty U›; ⟨z.1, z.2⟩))
  letI : Nonempty V := ⟨⟨genericPoint C, by
    change f.base (genericPoint C) ∈ U
    rw [hmap]
    exact hgen⟩⟩
  have hRank := dominant_affineRank_eq_functionFieldDegree
    f hmap U hU hV
  have hAlg : (f.appLE U V le_rfl).hom.toAlgebra =
      (f.app U).hom.toAlgebra := by
    change (f.appLE U (f ⁻¹ᵁ U) le_rfl).hom.toAlgebra =
      (f.app U).hom.toAlgebra
    rw [Scheme.Hom.appLE_eq_app]
  rw [← hAlg] at hRank
  change Module.finrank B.functionField C.functionField =
    Module.finrank R S at hRank
  calc
    (∑ x : {x : V // f x.1 = y.1},
      (C.ord (dominantFunctionFieldHom f hmap h) x.1.1 : ℚ) *
        (f.residueDegree x.1.1 : ℚ)) =
      ∑ x : {x : V // f x.1 = y.1},
        ((hV.primeIdealOf x.1).asIdeal.ramificationIdx R : ℚ) *
          (B.ord h y.1 : ℚ) * (f.residueDegree x.1.1 : ℚ) := by
            apply Finset.sum_congr rfl
            intro x _
            have hxy : f x.1.1 = y.1 := x.2
            have hyx : coheight (f x.1.1) = 1 := by simpa [hxy] using hy
            have hx : coheight x.1.1 = 1 :=
              finiteDominant_fiber_coheight_one hC f hmap x.1.1 hyx
            have hord := finiteDominant_normalCurve_schemeOrd_pullback_eq_ramification_mul
              f hmap hB hnormal U hU hV x.1 hx hyx h hh
            rw [← hAlg] at hord
            change C.ord (dominantFunctionFieldHom f hmap h) x.1.1 =
              ((hV.primeIdealOf x.1).asIdeal.ramificationIdx R : ℤ) *
                B.ord h (f x.1.1) at hord
            rw [hxy] at hord
            rw [hord]
            push_cast
            ring
    _ = (Module.finrank B.functionField C.functionField : ℚ) *
          (B.ord h y.1 : ℚ) := by rw [hsum, hRank]

end Negativity
