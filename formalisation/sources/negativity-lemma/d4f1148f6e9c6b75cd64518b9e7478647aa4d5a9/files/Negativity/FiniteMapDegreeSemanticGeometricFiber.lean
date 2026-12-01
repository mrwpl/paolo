import Negativity.FiniteMapDegreeSemanticGeometricOrder
import Negativity.FiniteMapDegreeSemanticCurveFiber
import Negativity.AffineFiberSum

/-! Weighted finite fibers reindexed by actual scheme points on a normal
target curve. The source curve may still be singular. -/

noncomputable section

open AlgebraicGeometry Order

namespace Negativity

universe u

theorem finiteDominant_normalCurve_geometricFiber_scalar
    {C B : Scheme.{u}} [IsIntegral C] [IsIntegral B] [IsNoetherian B]
    (f : C ⟶ B) [IsFinite f]
    (hB : Order.krullDim B = 1)
    (hnormal : ∀ x : B, IsIntegrallyClosed (B.presheaf.stalk x))
    (hmap : f.base (genericPoint C) = genericPoint B)
    (U : B.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (y : U) [hpmax : ((hU.primeIdealOf y).asIdeal).IsMaximal]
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
      ((hV.primeIdealOf x.1).asIdeal.ramificationIdx R : ℚ) * a *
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
  have hU_nonempty : U.carrier.Nonempty := by
    obtain ⟨z⟩ := ‹Nonempty U›
    exact ⟨z.1, z.2⟩
  have hgeneric : genericPoint B ∈ U :=
    ((genericPoint_spec B).mem_open_set_iff U.isOpen).mpr
      (by simpa using hU_nonempty)
  letI : Nonempty V := ⟨⟨genericPoint C, by
    change f.base (genericPoint C) ∈ U
    rw [hmap]
    exact hgeneric⟩⟩
  letI : IsDedekindDomain R :=
    normalCurve_affineOpen_sections_isDedekindDomain B hB hnormal U hU
  letI : IsDomain S := IsIntegral.component_integral V
  have hinj : Function.Injective (algebraMap R S) := by
    letI : IsDominant f := isDominant_of_map_genericPoint f hmap
    letI : IsReduced B := inferInstance
    letI : IsSchemeTheoreticallyDominant f :=
      IsSchemeTheoreticallyDominant.of_isDominant f
    change Function.Injective (f.appLE U V le_rfl).hom
    rw [Scheme.Hom.appLE_eq_app]
    exact f.app_injective U
  have hsum := finiteDomainAlgebra_dedekind_weighted_fiber_scalar
    R S hinj p a
  change (∑ q : p.primesOver S,
    (q.1.ramificationIdx R : ℚ) * a * (q.1.inertiaDeg R : ℚ)) =
      (Module.finrank R S : ℚ) * a at hsum
  calc
    (∑ x : {x : V // f x.1 = y.1},
      ((hV.primeIdealOf x.1).asIdeal.ramificationIdx R : ℚ) * a *
        (f.residueDegree x.1.1 : ℚ)) =
      ∑ q : p.primesOver S,
        (q.1.ramificationIdx R : ℚ) * a * (q.1.inertiaDeg R : ℚ) := by
          symm
          apply Fintype.sum_equiv E
            (fun q : p.primesOver S =>
              (q.1.ramificationIdx R : ℚ) * a * (q.1.inertiaDeg R : ℚ))
            (fun x : {x : V // f x.1 = y.1} =>
              ((hV.primeIdealOf x.1).asIdeal.ramificationIdx R : ℚ) * a *
                (f.residueDegree x.1.1 : ℚ))
          intro q
          have hprime := affineChart_primesOverEquivFiber_primeIdeal
            f U hU V hV le_rfl y q
          let x := E q
          have hy : f x.1.1 = y.1 := x.2
          haveI : ((hU.primeIdealOf ⟨f x.1.1, x.1.2⟩).asIdeal).IsMaximal := by
            simpa [hy] using hpmax
          have hres := finiteMap_affine_inertiaDeg_eq_residueDegree
            f U hU hV x.1
          have hAlg : (f.appLE U V le_rfl).hom.toAlgebra =
              (f.app U).hom.toAlgebra := by
            change (f.appLE U (f ⁻¹ᵁ U) le_rfl).hom.toAlgebra =
              (f.app U).hom.toAlgebra
            rw [Scheme.Hom.appLE_eq_app]
          change @Ideal.inertiaDeg S _ (hV.primeIdealOf x.1).asIdeal
            R _ ((f.app U).hom.toAlgebra) =
              f.residueDegree x.1.1 at hres
          have hres' : @Ideal.inertiaDeg S _ (hV.primeIdealOf x.1).asIdeal
              R _ ((f.appLE U V le_rfl).hom.toAlgebra) =
              f.residueDegree x.1.1 := by
            rw [hAlg]
            exact hres
          change (q.1.ramificationIdx R : ℚ) * a *
              (q.1.inertiaDeg R : ℚ) =
            ((hV.primeIdealOf x.1).asIdeal.ramificationIdx R : ℚ) * a *
              (f.residueDegree x.1.1 : ℚ)
          rw [← hres', hprime]
    _ = (Module.finrank R S : ℚ) * a := hsum

end Negativity
