import Negativity.FiniteMapDegreeSemanticAssociatedAllFibers
import Negativity.FiniteMapDegreeSemanticGlobalRegroup
import Negativity.CurveWeilDegree

/-! The signed degree of the actual associated Cartier divisor scales by
the positive degree of a finite dominant map of proper integral curves.
The source curve may be singular. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem CartierPresentation.associatedDivisor_finiteDominant_degree
    {k : Type u} [Field k]
    {C B Y : Scheme.{u}} [IsIntegral C] [IsNoetherian C]
    [IsIntegral B] [IsNoetherian B]
    [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (f : C ⟶ B) [IsFinite f] (i : B ⟶ Y)
    (sB : B ⟶ Spec (.of k)) [IsProper sB]
    (hmap : f.base (genericPoint C) = genericPoint B)
    (hC : Order.krullDim C = 1)
    (hB : Order.krullDim B = 1)
    (hnormal : ∀ y : B, IsIntegrallyClosed (B.presheaf.stalk y))
    (y₀ : Y)
    (h₀B : i.base (genericPoint B) ∈ P.chart y₀)
    (h₀C : (f ≫ i).base (genericPoint C) ∈ P.chart y₀) :
    letI : Algebra B.functionField C.functionField :=
      dominantFunctionFieldAlgebra f hmap
    curveWeilDegree (f ≫ sB)
      (P.associatedRationalSectionDivisorFrom (f ≫ i) y₀ h₀C) =
      (Module.finrank B.functionField C.functionField : ℚ) *
        curveWeilDegree sB
          (P.associatedRationalSectionDivisorFrom i y₀ h₀B) := by
  classical
  letI : Algebra B.functionField C.functionField :=
    dominantFunctionFieldAlgebra f hmap
  letI : IsProper (f ≫ sB) := inferInstance
  letI : CompactSpace C :=
    QuasiCompact.compactSpace_of_compactSpace (f ≫ sB)
  letI : CompactSpace B :=
    QuasiCompact.compactSpace_of_compactSpace sB
  let cC : QWeilDivisor C :=
    P.associatedRationalSectionDivisorFrom (f ≫ i) y₀ h₀C
  let cB : QWeilDivisor B := P.associatedRationalSectionDivisorFrom i y₀ h₀B
  let w : C → ℚ := fun x =>
    (cC : AlgebraicCycle C ℚ) x * ((f ≫ sB).residueDegree x : ℚ)
  let v : B → ℚ := fun y =>
    (cB : AlgebraicCycle B ℚ) y * (sB.residueDegree y : ℚ)
  have hw : (Function.support w).Finite :=
    (cC : AlgebraicCycle C ℚ).finite_support.subset (by
      intro x hx
      change w x ≠ 0 at hx
      by_contra hz
      have hc : (cC : AlgebraicCycle C ℚ) x = 0 := by
        exact not_ne_iff.mp hz
      exact hx (by simp [w, hc]))
  have hv : (Function.support v).Finite :=
    (cB : AlgebraicCycle B ℚ).finite_support.subset (by
      intro y hy
      change v y ≠ 0 at hy
      by_contra hz
      have hc : (cB : AlgebraicCycle B ℚ) y = 0 := by
        exact not_ne_iff.mp hz
      exact hy (by simp [v, hc]))
  have hfin (y : B) : (f.base ⁻¹' {y}).Finite :=
    f.finite_preimage_singleton y
  have hfib (y : B) :
      letI : Fintype {x : C // f x = y} := (hfin y).fintype
      ∑ x : {x : C // f x = y}, w x.1 =
        (Module.finrank B.functionField C.functionField : ℚ) * v y := by
    simpa only [w, v, cC, cB, mul_assoc] using
      (P.associatedDivisor_finiteDominant_allFibers
        f i sB hmap hC hB hnormal y₀ h₀B h₀C y)
  have hglobal := finsum_scalar_of_finite_fiber_scalar f.base w v
    (Module.finrank B.functionField C.functionField : ℚ) hw hv hfin hfib
  have hcdeg : curveWeilDegree (f ≫ sB) cC = ∑ᶠ x, w x := by
    unfold curveWeilDegree
    rw [AlgebraicCycle.degree_apply]
    apply finsum_congr
    intro x
    simp [w, nsmul_eq_mul, mul_comm]
  have hbdeg : curveWeilDegree sB cB = ∑ᶠ y, v y := by
    unfold curveWeilDegree
    rw [AlgebraicCycle.degree_apply]
    apply finsum_congr
    intro y
    simp [v, nsmul_eq_mul, mul_comm]
  change curveWeilDegree (f ≫ sB) cC =
    (Module.finrank B.functionField C.functionField : ℚ) *
      curveWeilDegree sB cB
  rw [hcdeg, hbdeg]
  exact hglobal

end Negativity
