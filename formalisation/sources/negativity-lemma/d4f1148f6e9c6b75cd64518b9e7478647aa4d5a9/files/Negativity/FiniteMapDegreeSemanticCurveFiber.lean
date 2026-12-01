import Negativity.FiniteMapDegreeSemanticNormalChart
import Negativity.ProjectiveFiniteChart

/-! The finite-flat weighted fiber formula on an arbitrary normal target
curve, not merely the two standard charts of the projective line. -/

noncomputable section

open AlgebraicGeometry Order

namespace Negativity

universe u

theorem finiteDominant_normalCurve_affineChart_weighted_fiber
    {C B : Scheme.{u}} [IsIntegral C] [IsIntegral B] [IsNoetherian B]
    (f : C ⟶ B) [IsFinite f]
    (hB : Order.krullDim B = 1)
    (hnormal : ∀ x : B, IsIntegrallyClosed (B.presheaf.stalk x))
    (hmap : f.base (genericPoint C) = genericPoint B)
    (U : B.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (p : Ideal Γ(B, U)) [p.IsPrime] :
    let V := f ⁻¹ᵁ U
    let R := Γ(B, U)
    let S := Γ(C, V)
    letI : Algebra R S := (f.app U).hom.toAlgebra
    letI : Module.Finite R S := f.finite_app U hU
    letI : Fintype (p.primesOver S) :=
      (Algebra.QuasiFinite.finite_primesOver (S := S) p).fintype
    ∑ q : p.primesOver S,
      q.1.ramificationIdx R * q.1.inertiaDeg R =
      Module.finrank R S := by
  let V := f ⁻¹ᵁ U
  let R := Γ(B, U)
  let S := Γ(C, V)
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
  letI : Algebra R S := (f.app U).hom.toAlgebra
  letI : Module.Finite R S := f.finite_app U hU
  have hinj : Function.Injective (algebraMap R S) := by
    letI : IsDominant f := isDominant_of_map_genericPoint f hmap
    letI : IsReduced B := inferInstance
    letI : IsSchemeTheoreticallyDominant f :=
      IsSchemeTheoreticallyDominant.of_isDominant f
    exact f.app_injective U
  exact finiteDomainAlgebra_dedekind_weighted_fiber_length R S hinj p

end Negativity
