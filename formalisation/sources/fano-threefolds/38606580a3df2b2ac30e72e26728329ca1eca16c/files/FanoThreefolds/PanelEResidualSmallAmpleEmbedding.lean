import FanoThreefolds.PanelEResidualSmallAmpleHyperplane
import StacksFrontier.AlgebraicGeometry.ProjCoherentCohomologyFinite.Basic
import StacksFrontier.AlgebraicGeometry.StalkwiseGeneration.Ample
import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.ComparisonNatural
import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.TwistSectionTransport
import StacksFrontier.AlgebraicGeometry.Topologies.Ph.ChowConsumption

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.AlgebraicGeometry.ProjBaseChange (polynomialComparison)
open Stacks.Ample (tensorPowModule)
open Stacks.AmpleProjectiveImmersion (projectiveSpaceTwistingSheaf)

universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds.PanelE

/-- A proper variety polarized by an ample invertible sheaf has an original-field
closed embedding in the polynomial projective space by a positive power of that sheaf. -/
theorem residualSmallAmple_exists_polarized_embedding {k : Type u} [Field k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProper s]
    (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A] (amp : Scheme.Modules.IsAmple X A) :
    ∃ (m : ℕ) (_ : 0 < m) (n : ℕ) (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k n)),
      IsClosedImmersion j ∧ j ≫ projToSpecCoeff k n = s ∧
      Nonempty (tensorPowModule X A (m : ℤ) ≅ smallAmpleHyperplane j) := by
  let S := Spec (.of k)
  obtain ⟨m, hm, high⟩ := Stacks.StalkwiseGeneration.exists_immersion_projectiveSpaceOver_of_isAmple s A
    ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X A).1 amp)
  obtain ⟨n, i, hi, his, ⟨e⟩⟩ := high m le_rfl
  letI : IsImmersion i := hi
  let c := (polynomialComparison k n).iso
  let j := i ≫ c.hom
  let p := projToSpecCoeff k n
  have overBase : j ≫ p = s := (Category.assoc _ _ _).trans
    ((congrArg (i ≫ ·) (polynomialComparison k n).toBase).trans his)
  letI : IsProper p := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k n
  letI : IsProper (j ≫ p) := by rw [overBase]; infer_instance
  letI : IsProper j := IsProper.of_comp j p
  letI : IsImmersion j := inferInstanceAs (IsImmersion (i ≫ c.hom))
  let M := projectiveSpaceTwistingSheaf n S
  let cmp : (Scheme.Modules.pullback c.inv).obj M ≅
      AlgebraicGeometry.ProjectiveSpectrum.Proj.twistingSheaf (polyGrading k n) 1 :=
    (Scheme.Modules.pullbackCongr (Stacks.ProjectiveCohomology.polynomialComparison_iso_inv k n)).app _ ≪≫
      Stacks.ProjectiveCohomology.pullbackProjModelIsoHomTwistOverIso k n 1
  have agree : j ≫ c.inv = i := by simp [j]
  refine ⟨m, hm, n, j, isClosedImmersion_of_isImmersion_of_isProper j, overBase, ⟨?_⟩⟩
  exact e ≪≫ (Scheme.Modules.pullbackCongr agree.symm).app _ ≪≫
    ((Scheme.Modules.pullbackComp j c.inv).app _).symm ≪≫ (Scheme.Modules.pullback j).mapIso cmp

end FanoThreefolds.PanelE
