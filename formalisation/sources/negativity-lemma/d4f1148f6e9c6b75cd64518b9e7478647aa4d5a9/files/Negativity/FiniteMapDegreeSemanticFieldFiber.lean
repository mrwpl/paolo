import Negativity.FiniteMapDegreeSemanticActualBaseFiber
import Negativity.FiniteMapDegreeSemanticFieldRankEquality

/-! Ground-field weighted fiber scaling by the degree of the actual
function-field extension. No separability hypothesis is used. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem finiteDominant_normalCurve_actualFieldDegreeFiber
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
    letI : Algebra B.functionField C.functionField :=
      dominantFunctionFieldAlgebra f hmap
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
      (Module.finrank B.functionField C.functionField : ℚ) * a *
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
  let w : {x : V // f x.1 = y.1} → ℚ := fun x =>
    (let yx : U := ⟨f x.1.1, x.1.2⟩
     let hxy : yx = y := Subtype.ext x.2
     let tx : Localization.AtPrime (hU.primeIdealOf yx).asIdeal :=
       hxy.symm ▸ t
     let Ex := affineOpen_localizationEquivStalk B U hU yx
     ((Ring.ord (C.presheaf.stalk x.1.1)
       ((f.stalkMap x.1.1).hom (Ex tx))).toNat : ℚ) * a)
  have hsum := finiteDominant_normalCurve_actualBaseWeightedParameterFiber
    f sB hB hnormal hmap U hU y t ht a
  change (∑ x : {x : V // f x.1 = y.1},
    w x * ((f ≫ sB).residueDegree x.1.1 : ℚ)) =
      (Module.finrank R S : ℚ) * a *
        (sB.residueDegree y.1 : ℚ) at hsum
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
  rw [← hRank] at hsum
  exact hsum

end Negativity
