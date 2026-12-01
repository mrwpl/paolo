import Negativity.FiniteMapDegreeSemanticFieldRankEquality
import Negativity.FiniteMapDegreeSemanticRankPositive

/-! Positivity of the degree of the actual generic field extension
for a finite dominant morphism of integral schemes. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem finiteDominant_functionField_degree_pos
    {C B : Scheme.{u}} [IsIntegral C] [IsIntegral B]
    (f : C ⟶ B) [IsFinite f]
    (hmap : f.base (genericPoint C) = genericPoint B)
    (U : B.Opens) (hU : IsAffineOpen U) [Nonempty U] :
    letI : Algebra B.functionField C.functionField :=
      dominantFunctionFieldAlgebra f hmap
    0 < Module.finrank B.functionField C.functionField := by
  let V := f ⁻¹ᵁ U
  let hV : IsAffineOpen V := hU.preimage f
  letI : Algebra B.functionField C.functionField :=
    dominantFunctionFieldAlgebra f hmap
  letI : Algebra Γ(B, U) Γ(C, V) := (f.app U).hom.toAlgebra
  have hgen : genericPoint B ∈ U :=
    ((genericPoint_spec B).mem_open_set_iff U.isOpen).mpr
      (by simpa using (show U.carrier.Nonempty from
        let ⟨z⟩ := ‹Nonempty U›; ⟨z.1, z.2⟩))
  letI : Nonempty V := ⟨⟨genericPoint C, by
    change f.base (genericPoint C) ∈ U
    rw [hmap]
    exact hgen⟩⟩
  letI : Module.Finite Γ(B, U) Γ(C, V) :=
    (RingHom.finite_algebraMap).mp (f.finite_app U hU)
  have hinj : Function.Injective (algebraMap Γ(B, U) Γ(C, V)) := by
    letI : IsDominant f := isDominant_of_map_genericPoint f hmap
    letI : IsReduced B := inferInstance
    letI : IsSchemeTheoreticallyDominant f :=
      IsSchemeTheoreticallyDominant.of_isDominant f
    exact f.app_injective U
  have hpositive := finiteDomainAlgebra_finrank_pos
    Γ(B, U) Γ(C, V) hinj
  have hRank := dominant_affineRank_eq_functionFieldDegree
    f hmap U hU hV
  rw [hRank]
  exact hpositive

end Negativity
