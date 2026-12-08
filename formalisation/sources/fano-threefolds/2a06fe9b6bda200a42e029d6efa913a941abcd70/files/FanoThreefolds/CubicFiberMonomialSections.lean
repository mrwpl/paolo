import FanoThreefolds.PanelBRemainingProposals
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.TwistSectionsCoeffAction

open CategoryTheory AlgebraicGeometry MvPolynomial Stacks.ProjectiveSpace.Cohomology
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds.PanelB.CubicFamily
noncomputable section
variable {k : Type u} [Field k]

/-- A nonzero equation supplies an actual nonzero coordinate of its projective parameter. -/
theorem exists_nonzero_coefficient (F : polyGrading k 4 3) (hn : F.val ≠ 0) :
    ∃ a : CoefficientIndex, coefficientTuple k F a ≠ 0 := by
  classical
  obtain ⟨v,hv⟩ := MvPolynomial.support_nonempty.mpr hn
  have h := mem_support_iff.mp hv
  refine ⟨(0,⟨v,?_⟩),h⟩
  rw [Finset.mem_finsuppAntidiag]
  refine ⟨?_,Finset.subset_univ _⟩
  rw [← Finsupp.degree_eq_sum,Finsupp.degree_eq_weight_one]
  exact (mem_homogeneousSubmodule 3 F.val).mp F.property h

theorem cubic_monomial_expansion (F : polyGrading k 4 3) :
    (∑ e : CubicExponents, F.val.coeff e.val • monomialCubic k e) = F := by
  classical
  have written := Stacks.UniversalForms.map_specialize_form (n:=4) (M:=1) (m:=3) k
    (fun _ => F.val) (fun _ => (mem_homogeneousSubmodule 3 F.val).mp F.property) 0
  apply Subtype.ext
  simpa [Stacks.UniversalForms.form,Stacks.UniversalForms.specialize,monomialCubic,
    Submodule.coe_sum,MvPolynomial.smul_monomial] using written

/-- The degree-section comparison uses the scalar action through the original
structure map, including after extension of the coefficient field. -/
def cubicSectionsLinear (k : Type u) [Field k] :
    polyGrading k 4 3 →ₗ[k] globalSectionsOverField k (projToSpecCoeff k 4) (ambientCubicLine k) where
  toFun F := degreeSection _ 3 F
  map_add' := degreeSection_add k 4 3
  map_smul' a F := by
    let P := ambientProjectiveSpace k
    let L := ambientCubicLine k
    let act (b : Γ(P,⊤)) (v : Γ(L,⊤)) : Γ(L,⊤) := b • v
    change degreeSection _ 3 (a • F) = act (((Scheme.ΓSpecIso (.of k)).inv ≫
      (projToSpecCoeff k 4).appLE ⊤ ⊤ (by simp)).hom a) (degreeSection _ 3 F)
    rw [ΓSpecIso_inv_comp_appLE_hom_eq_coeffScalar]
    exact (degreeSection_smul k 4 3 a F).symm

theorem section_expansion (F : polyGrading k 4 3) :
    (∑ e : CubicExponents, F.val.coeff e.val • cubicSectionsLinear k (monomialCubic k e)) =
      cubicSectionsLinear k F := by
  simpa only [map_sum,map_smul] using congrArg (cubicSectionsLinear k) (cubic_monomial_expansion F)
end
end FanoThreefolds.PanelB.CubicFamily
