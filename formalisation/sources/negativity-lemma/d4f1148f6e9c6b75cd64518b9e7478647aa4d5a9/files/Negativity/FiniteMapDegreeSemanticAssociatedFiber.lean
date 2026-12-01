import Negativity.FiniteMapDegreeSemanticDivisorCoeff
import Negativity.FiniteMapDegreeSemanticGeometricFiber
import Negativity.FiniteMapDegreeSemanticFieldRankEquality
import Negativity.FiniteMapDegreeSemanticResidueComp

/-! Fiberwise degree scaling for the actual associated Cartier divisor.
The source curve may be singular and may lie in the ambient divisor support. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem CartierPresentation.associatedDivisor_finiteDominant_fiber_scalar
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
    (U : B.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (y : U) [hpmax : ((hU.primeIdealOf y).asIdeal).IsMaximal]
    (hy : coheight y.1 = 1)
    (y₀ : Y)
    (h₀B : i.base (genericPoint B) ∈ P.chart y₀)
    (h₀C : (f ≫ i).base (genericPoint C) ∈ P.chart y₀) :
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
      (((P.associatedRationalSectionDivisorFrom (f ≫ i) y₀ h₀C :
        QWeilDivisor C) : AlgebraicCycle C ℚ) x.1.1) *
        ((f ≫ sB).residueDegree x.1.1 : ℚ) =
      (Module.finrank B.functionField C.functionField : ℚ) *
        (((P.associatedRationalSectionDivisorFrom i y₀ h₀B :
          QWeilDivisor B) : AlgebraicCycle B ℚ) y.1) *
        (sB.residueDegree y.1 : ℚ) := by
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
  let a : ℚ := ((P.associatedRationalSectionDivisorFrom i y₀ h₀B :
    QWeilDivisor B) : AlgebraicCycle B ℚ) y.1
  have hsum := finiteDominant_normalCurve_geometricFiber_scalar
    f hB hnormal hmap U hU y a
  change (∑ x : {x : V // f x.1 = y.1},
    ((hV.primeIdealOf x.1).asIdeal.ramificationIdx R : ℚ) * a *
      (f.residueDegree x.1.1 : ℚ)) = (Module.finrank R S : ℚ) * a at hsum
  have hV_nonempty : Nonempty V := by
    have hgen : genericPoint B ∈ U :=
      ((genericPoint_spec B).mem_open_set_iff U.isOpen).mpr
        (by simpa using (show U.carrier.Nonempty from
          let ⟨z⟩ := ‹Nonempty U›; ⟨z.1, z.2⟩))
    exact ⟨⟨genericPoint C, by
      change f.base (genericPoint C) ∈ U
      rw [hmap]
      exact hgen⟩⟩
  letI : Nonempty V := hV_nonempty
  have hRank := dominant_affineRank_eq_functionFieldDegree f hmap U hU hV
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
      (((P.associatedRationalSectionDivisorFrom (f ≫ i) y₀ h₀C :
        QWeilDivisor C) : AlgebraicCycle C ℚ) x.1.1) *
        ((f ≫ sB).residueDegree x.1.1 : ℚ)) =
      (∑ x : {x : V // f x.1 = y.1},
        ((hV.primeIdealOf x.1).asIdeal.ramificationIdx R : ℚ) * a *
          (f.residueDegree x.1.1 : ℚ)) *
          (sB.residueDegree y.1 : ℚ) := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro x _
            have hxy : f x.1.1 = y.1 := x.2
            have hcoeff := P.associatedDivisor_comp_finiteDominant_coefficient
              f i hmap hC hB hnormal U hU hV x.1 (by simpa [hxy] using hy)
                y₀ h₀B h₀C
            rw [← hAlg] at hcoeff
            have hcomp := scheme_residueDegree_comp f sB x.1.1
            rw [hxy] at hcomp
            rw [← hcomp]
            change _ = (((hV.primeIdealOf x.1).asIdeal.ramificationIdx R : ℚ) * a *
              (f.residueDegree x.1.1 : ℚ)) * (sB.residueDegree y.1 : ℚ)
            rw [hcoeff]
            push_cast
            simp only [hxy]
            dsimp [a]
            ring
    _ = (Module.finrank B.functionField C.functionField : ℚ) * a *
          (sB.residueDegree y.1 : ℚ) := by rw [hsum, hRank]

end Negativity
