import Negativity.FiniteMapDegreeSemanticAssociatedCoeff

/-! The actual associated Cartier sheaf's Weil-divisor coefficients
pull back with ramification index at codimension one. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem CartierPresentation.associatedDivisor_comp_finiteDominant_coefficient
    {C B Y : Scheme.{u}} [IsIntegral C] [IsNoetherian C]
    [IsIntegral B] [IsNoetherian B]
    [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (f : C ⟶ B) (i : B ⟶ Y)
    (hmap : f.base (genericPoint C) = genericPoint B)
    (hC : Order.krullDim C = 1)
    (hB : Order.krullDim B = 1)
    (hnormal : ∀ y : B, IsIntegrallyClosed (B.presheaf.stalk y))
    (U : B.Opens) (hU : IsAffineOpen U)
    (hV : IsAffineOpen (f ⁻¹ᵁ U))
    (x : f ⁻¹ᵁ U) (hy : coheight (f x.1) = 1)
    (y₀ : Y)
    (h₀B : i.base (genericPoint B) ∈ P.chart y₀)
    (h₀C : (f ≫ i).base (genericPoint C) ∈ P.chart y₀) :
    let V := f ⁻¹ᵁ U
    let R := Γ(B, U)
    let S := Γ(C, V)
    letI : Algebra R S := (f.app U).hom.toAlgebra
    let y : U := ⟨f x.1, x.2⟩
    let p := (hU.primeIdealOf y).asIdeal
    let q := (hV.primeIdealOf x).asIdeal
    letI : q.LiesOver p := by
      constructor
      have he := (affineChart_under_eq_iff_fiber f U hU V hV le_rfl x y).mpr rfl
      rw [Scheme.Hom.appLE_eq_app] at he
      simpa only [Ideal.under_def, RingHom.algebraMap_toAlgebra] using he.symm
    ((P.associatedRationalSectionDivisorFrom (f ≫ i) y₀ h₀C :
      QWeilDivisor C) : AlgebraicCycle C ℚ) x.1 =
      (q.ramificationIdx R : ℚ) *
        ((P.associatedRationalSectionDivisorFrom i y₀ h₀B :
          QWeilDivisor B) : AlgebraicCycle B ℚ) (f x.1) := by
  let V := f ⁻¹ᵁ U
  let R := Γ(B, U)
  let S := Γ(C, V)
  letI : Algebra R S := (f.app U).hom.toAlgebra
  let y : U := ⟨f x.1, x.2⟩
  let p : Ideal R := (hU.primeIdealOf y).asIdeal
  let q : Ideal S := (hV.primeIdealOf x).asIdeal
  letI : q.LiesOver p := by
    constructor
    have he := (affineChart_under_eq_iff_fiber f U hU V hV le_rfl x y).mpr rfl
    rw [Scheme.Hom.appLE_eq_app] at he
    simpa only [Ideal.under_def, RingHom.algebraMap_toAlgebra] using he.symm
  have horder := P.associatedOrder_comp_finiteDominant
    f i hmap hC hB hnormal U hU hV x hy y₀ h₀B h₀C
  change P.associatedRationalSectionOrderFrom (f ≫ i) y₀ h₀C x.1 =
    (q.ramificationIdx R : ℤ) *
      P.associatedRationalSectionOrderFrom i y₀ h₀B (f x.1) at horder
  rw [P.associatedRationalSectionDivisorFrom_apply,
    P.associatedRationalSectionDivisorFrom_apply]
  change (P.associatedRationalSectionOrderFrom (f ≫ i) y₀ h₀C x.1 : ℚ) =
    (q.ramificationIdx R : ℚ) *
      (P.associatedRationalSectionOrderFrom i y₀ h₀B (f x.1) : ℚ)
  exact_mod_cast horder

end Negativity
