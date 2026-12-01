import Negativity.FiniteMapDegreeSemanticActualStalkFiber
import Negativity.FiniteMapDegreeSemanticResidueComp

/-! Ground-field weighted finite fiber formula for an arbitrary local
uniformizer in a normal target curve, with actual stalk pullback. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem finiteDominant_normalCurve_actualBaseWeightedParameterFiber
    {k : Type u} [Field k]
    {C B : Scheme.{u}} [IsIntegral C] [IsIntegral B] [IsNoetherian B]
    (f : C ⟶ B) [IsFinite f] (sB : B ⟶ Spec (.of k))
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
    let w : {x : V // f x.1 = y.1} → ℚ := fun x =>
      (let yx : U := ⟨f x.1.1, x.1.2⟩
       let hxy : yx = y := Subtype.ext x.2
       let tx : Localization.AtPrime (hU.primeIdealOf yx).asIdeal :=
         hxy.symm ▸ t
       let Ex := affineOpen_localizationEquivStalk B U hU yx
       ((Ring.ord (C.presheaf.stalk x.1.1)
         ((f.stalkMap x.1.1).hom (Ex tx))).toNat : ℚ) * a)
    ∑ x : {x : V // f x.1 = y.1},
      w x * ((f ≫ sB).residueDegree x.1.1 : ℚ) =
      (Module.finrank R S : ℚ) * a * (sB.residueDegree y.1 : ℚ) := by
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
  let w : {x : V // f x.1 = y.1} → ℚ := fun x =>
    (let yx : U := ⟨f x.1.1, x.1.2⟩
     let hxy : yx = y := Subtype.ext x.2
     let tx : Localization.AtPrime (hU.primeIdealOf yx).asIdeal :=
       hxy.symm ▸ t
     let Ex := affineOpen_localizationEquivStalk B U hU yx
     ((Ring.ord (C.presheaf.stalk x.1.1)
       ((f.stalkMap x.1.1).hom (Ex tx))).toNat : ℚ) * a)
  have hsum := finiteDominant_normalCurve_actualStalkParameterFiber_scalar
    f hB hnormal hmap U hU y t ht a
  change (∑ x : {x : V // f x.1 = y.1},
    w x * (f.residueDegree x.1.1 : ℚ)) =
      (Module.finrank R S : ℚ) * a at hsum
  calc
    (∑ x : {x : V // f x.1 = y.1},
      w x * ((f ≫ sB).residueDegree x.1.1 : ℚ)) =
      (∑ x : {x : V // f x.1 = y.1},
        w x * (f.residueDegree x.1.1 : ℚ)) *
          (sB.residueDegree y.1 : ℚ) := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro x _
            have hy : f x.1.1 = y.1 := x.2
            have hcomp := scheme_residueDegree_comp f sB x.1.1
            rw [hy] at hcomp
            rw [← hcomp]
            push_cast
            ring
    _ = (Module.finrank R S : ℚ) * a *
          (sB.residueDegree y.1 : ℚ) := by rw [hsum]

end Negativity
