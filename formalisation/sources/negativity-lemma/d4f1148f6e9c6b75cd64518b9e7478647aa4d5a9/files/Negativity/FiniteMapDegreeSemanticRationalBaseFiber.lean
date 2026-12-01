import Negativity.FiniteMapDegreeSemanticRationalFiber
import Negativity.FiniteMapDegreeSemanticResidueComp

/-! Signed rational fiber formula weighted by degrees over an arbitrary
ground field. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem finiteDominant_normalCurve_rationalBaseFiber_scalar
    {k : Type u} [Field k]
    {C B : Scheme.{u}} [IsIntegral C] [IsIntegral B]
    [IsLocallyNoetherian C] [IsNoetherian B]
    (f : C ⟶ B) [IsFinite f]
    (sB : B ⟶ Spec (.of k))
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
        ((f ≫ sB).residueDegree x.1.1 : ℚ) =
      (Module.finrank B.functionField C.functionField : ℚ) *
        (B.ord h y.1 : ℚ) * (sB.residueDegree y.1 : ℚ) := by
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
  have hsum := finiteDominant_normalCurve_rationalFiber_scalar
    f hC hB hnormal hmap U hU y hy h hh
  change (∑ x : {x : V // f x.1 = y.1},
    (C.ord (dominantFunctionFieldHom f hmap h) x.1.1 : ℚ) *
      (f.residueDegree x.1.1 : ℚ)) =
    (Module.finrank B.functionField C.functionField : ℚ) *
      (B.ord h y.1 : ℚ) at hsum
  calc
    (∑ x : {x : V // f x.1 = y.1},
      (C.ord (dominantFunctionFieldHom f hmap h) x.1.1 : ℚ) *
        ((f ≫ sB).residueDegree x.1.1 : ℚ)) =
      (∑ x : {x : V // f x.1 = y.1},
        (C.ord (dominantFunctionFieldHom f hmap h) x.1.1 : ℚ) *
          (f.residueDegree x.1.1 : ℚ)) *
          (sB.residueDegree y.1 : ℚ) := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro x _
            have hxy : f x.1.1 = y.1 := x.2
            have hcomp := scheme_residueDegree_comp f sB x.1.1
            rw [hxy] at hcomp
            rw [← hcomp]
            push_cast
            ring
    _ = (Module.finrank B.functionField C.functionField : ℚ) *
          (B.ord h y.1 : ℚ) * (sB.residueDegree y.1 : ℚ) := by rw [hsum]

end Negativity
