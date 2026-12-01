import Negativity.FiniteMapDegreeSemanticFiberChart
import Negativity.FiniteMapDegreeSemanticTargetMaximal

/-! The associated Cartier divisor's signed degree contribution scales
by function-field degree on every finite fiber, including the generic fiber.
The geometric source curve may be singular. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem CartierPresentation.associatedDivisor_finiteDominant_allFibers
    {k : Type u} [Field k]
    {C B Y : Scheme.{u}} [IsIntegral C] [IsNoetherian C]
    [IsIntegral B] [IsNoetherian B]
    [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (f : C ⟶ B) [IsFinite f] (i : B ⟶ Y)
    (sB : B ⟶ Spec (.of k))
    (hmap : f.base (genericPoint C) = genericPoint B)
    (hC : Order.krullDim C = 1)
    (hB : Order.krullDim B = 1)
    (hnormal : ∀ y : B, IsIntegrallyClosed (B.presheaf.stalk y))
    (y₀ : Y)
    (h₀B : i.base (genericPoint B) ∈ P.chart y₀)
    (h₀C : (f ≫ i).base (genericPoint C) ∈ P.chart y₀)
    (y : B) :
    letI : Fintype {x : C // f x = y} := (f.finite_preimage_singleton y).fintype
    letI : Algebra B.functionField C.functionField :=
      dominantFunctionFieldAlgebra f hmap
    ∑ x : {x : C // f x = y},
      (((P.associatedRationalSectionDivisorFrom (f ≫ i) y₀ h₀C :
        QWeilDivisor C) : AlgebraicCycle C ℚ) x.1) *
        ((f ≫ sB).residueDegree x.1 : ℚ) =
      (Module.finrank B.functionField C.functionField : ℚ) *
        (((P.associatedRationalSectionDivisorFrom i y₀ h₀B :
          QWeilDivisor B) : AlgebraicCycle B ℚ) y) *
        (sB.residueDegree y : ℚ) := by
  letI : Fintype {x : C // f x = y} :=
    (f.finite_preimage_singleton y).fintype
  letI : Algebra B.functionField C.functionField :=
    dominantFunctionFieldAlgebra f hmap
  by_cases hy : coheight y = 1
  · obtain ⟨_, ⟨U, hU, rfl⟩, hyU, -⟩ :=
      B.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
    let yu : U := ⟨y, hyU⟩
    letI : Nonempty U := ⟨yu⟩
    letI : ((hU.primeIdealOf yu).asIdeal).IsMaximal :=
      curve_affinePoint_isMaximal_of_coheight_one B hB U hU yu hy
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
    let p : Ideal R := (hU.primeIdealOf yu).asIdeal
    let E := affineChart_primesOverEquivFiber f U hU V hV le_rfl yu
    letI : Fintype (p.primesOver S) :=
      (Algebra.QuasiFinite.finite_primesOver (S := S) p).fintype
    letI : Fintype {x : V // f x.1 = yu.1} := Fintype.ofEquiv _ E
    have hlocal := P.associatedDivisor_finiteDominant_fiber_scalar
      f i sB hmap hC hB hnormal U hU yu hy y₀ h₀B h₀C
    change (∑ x : {x : V // f x.1 = yu.1},
      (((P.associatedRationalSectionDivisorFrom (f ≫ i) y₀ h₀C :
        QWeilDivisor C) : AlgebraicCycle C ℚ) x.1.1) *
        ((f ≫ sB).residueDegree x.1.1 : ℚ)) =
      (Module.finrank B.functionField C.functionField : ℚ) *
        (((P.associatedRationalSectionDivisorFrom i y₀ h₀B :
          QWeilDivisor B) : AlgebraicCycle B ℚ) y) *
        (sB.residueDegree y : ℚ) at hlocal
    rw [← hlocal]
    exact (Fintype.sum_equiv (finiteMap_fiberChartEquiv f U y hyU)
      (fun x : {x : C // f x = y} =>
        (((P.associatedRationalSectionDivisorFrom (f ≫ i) y₀ h₀C :
          QWeilDivisor C) : AlgebraicCycle C ℚ) x.1) *
          ((f ≫ sB).residueDegree x.1 : ℚ))
      (fun x : {x : V // f x.1 = y} =>
        (((P.associatedRationalSectionDivisorFrom (f ≫ i) y₀ h₀C :
          QWeilDivisor C) : AlgebraicCycle C ℚ) x.1.1) *
          ((f ≫ sB).residueDegree x.1.1 : ℚ))
      (by intro x; rfl))
  · let cC : QWeilDivisor C :=
      P.associatedRationalSectionDivisorFrom (f ≫ i) y₀ h₀C
    let cB : QWeilDivisor B := P.associatedRationalSectionDivisorFrom i y₀ h₀B
    have hBzero : (cB : AlgebraicCycle B ℚ) y = 0 := by
      by_contra hne
      exact hy (cB.property hne)
    have hCzero (x : {x : C // f x = y}) :
        (cC : AlgebraicCycle C ℚ) x.1 = 0 := by
      by_contra hne
      have hx : coheight x.1 = 1 := cC.property hne
      have hy' := finiteMap_image_coheight_one f hB x.1 hx
      rw [x.2] at hy'
      exact hy hy'
    change (∑ x : {x : C // f x = y},
      (cC : AlgebraicCycle C ℚ) x.1 *
        ((f ≫ sB).residueDegree x.1 : ℚ)) =
      (Module.finrank B.functionField C.functionField : ℚ) *
        (cB : AlgebraicCycle B ℚ) y * (sB.residueDegree y : ℚ)
    simp [hBzero, hCzero]

end Negativity
