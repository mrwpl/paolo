import Negativity.FiniteMapDegreeSemanticGeometricFiber
import Negativity.FiniteMapDegreeSemanticGenericRank

/-! The finite-map fiber projection formula with actual orders of a
pulled target local parameter in source stalks. -/

noncomputable section

open AlgebraicGeometry Order

namespace Negativity

universe u

theorem finiteDominant_normalCurve_geometricParameterFiber_scalar
    {C B : Scheme.{u}} [IsIntegral C] [IsIntegral B] [IsNoetherian B]
    (f : C ⟶ B) [IsFinite f]
    (hB : Order.krullDim B = 1)
    (hnormal : ∀ x : B, IsIntegrallyClosed (B.presheaf.stalk x))
    (hmap : f.base (genericPoint C) = genericPoint B)
    (U : B.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (y : U) [hpmax : ((hU.primeIdealOf y).asIdeal).IsMaximal]
    (t : Γ(B, U))
    (hp : (hU.primeIdealOf y).asIdeal = Ideal.span {t})
    (a : ℚ) :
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
    let p := (hU.primeIdealOf y).asIdeal
    let E := affineChart_primesOverEquivFiber f U hU V hV le_rfl y
    letI : Fintype (p.primesOver S) :=
      (Algebra.QuasiFinite.finite_primesOver (S := S) p).fintype
    letI : Fintype {x : V // f x.1 = y.1} := Fintype.ofEquiv _ E
    ∑ x : {x : V // f x.1 = y.1},
      ((Ring.ord (C.presheaf.stalk x.1.1)
        (C.presheaf.germ V x.1.1 x.1.2 ((f.app U).hom t))).toNat : ℚ) * a *
        (f.residueDegree x.1.1 : ℚ) =
      (Module.finrank R S : ℚ) * a := by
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
  let p : Ideal R := (hU.primeIdealOf y).asIdeal
  let E := affineChart_primesOverEquivFiber f U hU V hV le_rfl y
  letI : Fintype (p.primesOver S) :=
    (Algebra.QuasiFinite.finite_primesOver (S := S) p).fintype
  letI : Fintype {x : V // f x.1 = y.1} := Fintype.ofEquiv _ E
  have hsum := finiteDominant_normalCurve_geometricFiber_scalar
    f hB hnormal hmap U hU y a
  change (∑ x : {x : V // f x.1 = y.1},
    ((hV.primeIdealOf x.1).asIdeal.ramificationIdx R : ℚ) * a *
      (f.residueDegree x.1.1 : ℚ)) =
        (Module.finrank R S : ℚ) * a at hsum
  calc
    (∑ x : {x : V // f x.1 = y.1},
      ((Ring.ord (C.presheaf.stalk x.1.1)
        (C.presheaf.germ V x.1.1 x.1.2 ((f.app U).hom t))).toNat : ℚ) * a *
        (f.residueDegree x.1.1 : ℚ)) =
      ∑ x : {x : V // f x.1 = y.1},
        ((hV.primeIdealOf x.1).asIdeal.ramificationIdx R : ℚ) * a *
          (f.residueDegree x.1.1 : ℚ) := by
            apply Finset.sum_congr rfl
            intro x _
            have hy : f x.1.1 = y.1 := x.2
            have hpy : (hU.primeIdealOf ⟨f x.1.1, x.1.2⟩).asIdeal =
                Ideal.span {t} := by
              simpa [hy] using hp
            have hord := finiteMap_affine_localParameter_order_eq_ramificationIdx
              f U hU hV x.1 t hpy
            change (Ring.ord (C.presheaf.stalk x.1.1)
              (C.presheaf.germ V x.1.1 x.1.2 ((f.app U).hom t))).toNat =
                @Ideal.ramificationIdx S _ (hV.primeIdealOf x.1).asIdeal
                  R _ ((f.app U).hom.toAlgebra) at hord
            have hAlg : (f.appLE U V le_rfl).hom.toAlgebra =
                (f.app U).hom.toAlgebra := by
              change (f.appLE U (f ⁻¹ᵁ U) le_rfl).hom.toAlgebra =
                (f.app U).hom.toAlgebra
              rw [Scheme.Hom.appLE_eq_app]
            rw [← hAlg] at hord
            rw [hord]
    _ = (Module.finrank R S : ℚ) * a := hsum

end Negativity
