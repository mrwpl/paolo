import FanoThreefolds.CubicFiberParameterTwists
import StacksFrontier.AlgebraicGeometry.Constructions.ProjDegreeOneRepresents
import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceModuli.UnitTuple
import StacksFrontier.AlgebraicGeometry.Divisors.IdealSubmoduleFlatPullback

open CategoryTheory AlgebraicGeometry MvPolynomial Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.ProjectiveSpace.Cohomology
universe u

namespace FanoThreefolds.PanelB.CubicFamily
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K]

def zeroVariable : polyGrading K 0 1 :=
  ⟨X (0 : Fin 1), (MvPolynomial.mem_homogeneousSubmodule _ _).2 (MvPolynomial.isHomogeneous_X _ _)⟩

abbrev zeroLine : (AlgebraicGeometry.Proj (polyGrading K 0)).Modules :=
  twistingSheaf (polyGrading K 0) (1 : ℤ)

local instance : Stacks.Ample.IsInvertibleModule _ (zeroLine K) :=
  Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf _
    (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading K 0) 1

theorem zeroVariable_nowhereZero (y : AlgebraicGeometry.Proj (polyGrading K 0)) :
    y ∈ Stacks.NonvanishingOpen.nonvanishingOpen _ (zeroLine K) (degreeSection _ 1 (zeroVariable K)) := by
  change y ∈ Stacks.Ample.nonvanishingLocus (zeroLine K) _
  have nv := Stacks.AlgebraicGeometry.ProjDegreeOneRepresents.nonvanishingLocus_degreeSection_eq_basicOpen
    (polyGrading K 0) (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top _ K)
    (d := 1) Nat.one_pos 1 (zeroVariable K)
  apply nv.ge
  have top := Stacks.AlgebraicGeometry.ProjPolyChart.iSup_basicOpen_X_eq_top K 0
  obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (top.ge (Set.mem_univ y))
  have hi0 : i = 0 := Fin.ext (by omega)
  subst i
  exact hi

def zeroLineFrame : Stacks.Ample.unitModule (AlgebraicGeometry.Proj (polyGrading K 0)) ≅ zeroLine K := by
  let s := degreeSection (polyGrading K 0) 1 (zeroVariable K)
  let φ := (zeroLine K).unitHomEquiv.symm (Stacks.Divisors.sectionsOfTop (zeroLine K) s)
  exact @asIso _ _ _ _ φ (Stacks.ProjectiveSpaceModuli.isIso_unitHomEquiv_symm_sectionsOfTop
    (zeroLine K) s (zeroVariable_nowhereZero K))

theorem zeroLineFrame_apply (r : Γ(AlgebraicGeometry.Proj (polyGrading K 0),⊤)) :
    (zeroLineFrame K).hom.app ⊤ r =
      r • (show Γ(zeroLine K, ⊤) from degreeSection (polyGrading K 0) 1 (zeroVariable K)) := by
  let s : Γ(zeroLine K, ⊤) := degreeSection (polyGrading K 0) 1 (zeroVariable K)
  refine (Scheme.Modules.unitHomEquiv_symm_app_apply (zeroLine K)
    (Stacks.Divisors.sectionsOfTop (zeroLine K) s) ⊤ r).trans ?_
  rw [Stacks.Divisors.sectionsOfTop_eval_top]
  change r • (zeroLine K).presheaf.map (𝟙 _) s = r • s
  rw [(zeroLine K).presheaf.map_id]
  rfl

theorem zeroLineFrame_inv_coordinate (r : K) :
    (zeroLineFrame K).inv.app ⊤ (degreeSection (polyGrading K 0) 1 (r • zeroVariable K)) =
      (show Γ(Stacks.Ample.unitModule (AlgebraicGeometry.Proj (polyGrading K 0)),⊤) from coeffScalar K 0 r) := by
  have formula : (zeroLineFrame K).hom.app ⊤ (coeffScalar K 0 r) =
      degreeSection (polyGrading K 0) 1 (r • zeroVariable K) :=
    (zeroLineFrame_apply K _).trans (degreeSection_smul K 0 1 r (zeroVariable K))
  rw [← formula]
  let O := Stacks.Ample.unitModule (AlgebraicGeometry.Proj (polyGrading K 0))
  exact congrArg (fun f : O ⟶ O => f.app ⊤ (show Γ(O, ⊤) from coeffScalar K 0 r))
    (zeroLineFrame K).hom_inv_id

end
end FanoThreefolds.PanelB.CubicFamily
