import Negativity.FiniteMapDegreeSemanticTransitionComp
import Negativity.FiniteMapDegreeSemanticArbitraryLocal
import Negativity.FiniteMapDegreeSemanticFiberCodim
import Negativity.DegreeAssociatedSigned

/-! Pointwise finite-map scaling for the actual signed Cartier sheaf
rational-section coefficient. This permits the curve to lie inside the
ambient divisor support. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem CartierPresentation.associatedOrder_comp_finiteDominant
    {C B Y : Scheme.{u}} [IsIntegral C] [IsIntegral B]
    [IsLocallyNoetherian C] [IsNoetherian B]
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
    P.associatedRationalSectionOrderFrom (f ≫ i) y₀ h₀C x.1 =
      (q.ramificationIdx R : ℤ) *
        P.associatedRationalSectionOrderFrom i y₀ h₀B (f x.1) := by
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
  have hx : coheight x.1 = 1 :=
    finiteDominant_fiber_coheight_one hC f hmap x.1 hy
  let y₁ := i.base (f x.1)
  have hB₁ : i.base (genericPoint B) ∈ P.chart y₁ :=
    P.generic_mem_chart_of_mem i (f x.1) y₁ (P.mem_chart y₁)
  have hC₁ : (f ≫ i).base (genericPoint C) ∈ P.chart y₁ :=
    P.generic_mem_chart_of_mem (f ≫ i) x.1 y₁ (P.mem_chart y₁)
  have hB₀ : i.base (f.base (genericPoint C)) ∈ P.chart y₀ := by
    simpa [hmap] using h₀B
  have hB₁' : i.base (f.base (genericPoint C)) ∈ P.chart y₁ := by
    simpa [hmap] using hB₁
  have htrans := P.transitionPullback_comp_dominant
    f i hmap (genericPoint C) y₀ y₁ hB₀ hB₁' h₀C hC₁
  have hBtrans : P.transitionPullback i (genericPoint B)
      y₀ y₁ h₀B hB₁ ≠ 0 :=
    P.transitionPullback_ne_zero i (genericPoint B) y₀ y₁ h₀B hB₁
  let h := (P.transitionPullback i (genericPoint B)
    y₀ y₁ h₀B hB₁)⁻¹
  have hh : h ≠ 0 := inv_ne_zero hBtrans
  have hfunctor : dominantFunctionFieldHom f hmap h =
      (P.transitionPullback (f ≫ i) (genericPoint C)
        y₀ y₁ h₀C hC₁)⁻¹ := by
    change dominantFunctionFieldHom f hmap
      (P.transitionPullback i (genericPoint B) y₀ y₁ h₀B hB₁)⁻¹ = _
    rw [map_inv₀]
    simpa [hmap] using htrans
  have horder := finiteDominant_normalCurve_schemeOrd_pullback_eq_ramification_mul
    f hmap hB hnormal U hU hV x hx hy h hh
  change C.ord (dominantFunctionFieldHom f hmap h) x.1 =
    (q.ramificationIdx R : ℤ) * B.ord h (f x.1) at horder
  change P.associatedRationalSectionOrderFrom (f ≫ i) y₀ h₀C x.1 =
    (q.ramificationIdx R : ℤ) *
      P.associatedRationalSectionOrderFrom i y₀ h₀B (f x.1)
  unfold CartierPresentation.associatedRationalSectionOrderFrom
  simp only [Scheme.Hom.comp_apply] at *
  rw [← hfunctor]
  exact horder

end Negativity
