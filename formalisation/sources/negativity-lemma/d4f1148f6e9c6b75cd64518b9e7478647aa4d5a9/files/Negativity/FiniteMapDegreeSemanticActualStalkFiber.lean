import Negativity.FiniteMapDegreeSemanticActualStalkParameter
import Negativity.FiniteMapDegreeSemanticGeometricFiber

/-! The finite fiber projection formula for an arbitrary target-stalk
uniformizer, with actual stalk pullback and residue degrees. -/

noncomputable section

open AlgebraicGeometry Order

namespace Negativity

universe u

private theorem stalkParameter_transport
    {B : Scheme.{u}} (U : B.Opens) (hU : IsAffineOpen U)
    {z y : U} (h : z = y)
    (t : Localization.AtPrime (hU.primeIdealOf y).asIdeal)
    (ht : IsLocalRing.maximalIdeal
      (Localization.AtPrime (hU.primeIdealOf y).asIdeal) = Ideal.span {t}) :
    IsLocalRing.maximalIdeal
      (Localization.AtPrime (hU.primeIdealOf z).asIdeal) =
      Ideal.span {h.symm ▸ t} := by
  cases h
  simpa using ht

theorem finiteDominant_normalCurve_actualStalkParameterFiber_scalar
    {C B : Scheme.{u}} [IsIntegral C] [IsIntegral B] [IsNoetherian B]
    (f : C ⟶ B) [IsFinite f]
    (hB : Order.krullDim B = 1)
    (hnormal : ∀ x : B, IsIntegrallyClosed (B.presheaf.stalk x))
    (hmap : f.base (genericPoint C) = genericPoint B)
    (U : B.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (y : U) [hpmax : ((hU.primeIdealOf y).asIdeal).IsMaximal]
    (t : Localization.AtPrime (hU.primeIdealOf y).asIdeal)
    (ht : IsLocalRing.maximalIdeal
      (Localization.AtPrime (hU.primeIdealOf y).asIdeal) = Ideal.span {t})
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
      (let yx : U := ⟨f x.1.1, x.1.2⟩
       let hxy : yx = y := Subtype.ext x.2
       let tx : Localization.AtPrime (hU.primeIdealOf yx).asIdeal :=
         hxy.symm ▸ t
       let Ex := affineOpen_localizationEquivStalk B U hU yx
      ((Ring.ord (C.presheaf.stalk x.1.1)
        ((f.stalkMap x.1.1).hom (Ex tx))).toNat : ℚ) * a *
        (f.residueDegree x.1.1 : ℚ)) =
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
      (let yx : U := ⟨f x.1.1, x.1.2⟩
       let hxy : yx = y := Subtype.ext x.2
       let tx : Localization.AtPrime (hU.primeIdealOf yx).asIdeal :=
         hxy.symm ▸ t
       let Ex := affineOpen_localizationEquivStalk B U hU yx
      ((Ring.ord (C.presheaf.stalk x.1.1)
        ((f.stalkMap x.1.1).hom (Ex tx))).toNat : ℚ) * a *
        (f.residueDegree x.1.1 : ℚ))) =
      ∑ x : {x : V // f x.1 = y.1},
        ((hV.primeIdealOf x.1).asIdeal.ramificationIdx R : ℚ) * a *
          (f.residueDegree x.1.1 : ℚ) := by
            apply Finset.sum_congr rfl
            intro x _
            have hy : f x.1.1 = y.1 := x.2
            let yx : U := ⟨f x.1.1, x.1.2⟩
            have hxy : yx = y := Subtype.ext hy
            let tx : Localization.AtPrime (hU.primeIdealOf yx).asIdeal :=
              hxy.symm ▸ t
            let Ex := affineOpen_localizationEquivStalk B U hU yx
            have hty : IsLocalRing.maximalIdeal
                (Localization.AtPrime (hU.primeIdealOf yx).asIdeal) =
                Ideal.span {tx} := by
              exact stalkParameter_transport U hU hxy t ht
            have hord := finiteMap_actualStalkParameter_order_eq_ramificationIdx
              f U hU hV x.1 tx hty
            change (Ring.ord (C.presheaf.stalk x.1.1)
              ((f.stalkMap x.1.1).hom (Ex tx))).toNat =
                @Ideal.ramificationIdx S _ (hV.primeIdealOf x.1).asIdeal
                  R _ ((f.app U).hom.toAlgebra) at hord
            have hAlg : (f.appLE U V le_rfl).hom.toAlgebra =
                (f.app U).hom.toAlgebra := by
              change (f.appLE U (f ⁻¹ᵁ U) le_rfl).hom.toAlgebra =
                (f.app U).hom.toAlgebra
              rw [Scheme.Hom.appLE_eq_app]
            rw [← hAlg] at hord
            dsimp only
            rw [hord]
    _ = (Module.finrank R S : ℚ) * a := hsum

end Negativity
