import FanoThreefolds.PanelEProjectedBertini
import FanoThreefolds.PanelEImageGeometry

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections (globalSectionsModule)
open ProjectiveSpectrum.Proj (twistingSheaf)
open MMP.Threefold.Bridges

universe u
namespace FanoThreefolds.PanelE.LowGenus

attribute [local instance] MvPolynomial.gradedAlgebra globalSectionsModule recognitionDivisorInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

/-- Choose a regular integral member on an integral embedded scheme of dimension at least two.
The closed immersion can be given by a subsystem with a proper linear span. -/
theorem integralEmbeddedSection {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {Y : Scheme.{u}} [IsIntegral Y] (p : Y ⟶ Spec (.of k)) [IsProper p]
    {d : ℕ} (dim : topologicalKrullDim Y = d) (two : 2 ≤ d) {N : ℕ}
    (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k N)) [IsClosedImmersion i]
    (tri : i ≫ projToSpecCoeff k N = p) (L : Y.Modules) [Stacks.Ample.IsInvertibleModule Y L]
    (e : (Scheme.Modules.pullback i).obj (twistingSheaf (polyGrading k N) 1) ≅ L) :
    ∃ t : L.sections, t.eval (op ⊤) ≠ 0 ∧
      IsRegularSection Y.sheaf.obj Y.ringCatSheaf.2 t ∧ IsIntegral (zeroScheme Y L (t.eval (op ⊤))).subscheme := by
  let P := AlgebraicGeometry.Proj (polyGrading k N)
  let W : Set P := Set.range i
  let T := twistingSheaf (polyGrading k N) 1
  letI : Stacks.Ample.IsInvertibleModule P T :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf _
      (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k N) 1
  letI : Stacks.Ample.IsInvertibleModule Y ((Scheme.Modules.pullback i).obj T) :=
    isInvertible_pullbackObj i T
  letI : IsVariety k p := { toIsIntegral := inferInstance }
  letI : Y.Over (Spec (.of k)) := ⟨p⟩
  letI : IsVariety k (Y ↘ Spec (.of k)) := inferInstanceAs (IsVariety k p)
  letI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian (projToSpecCoeff k N)
  letI : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace (projToSpecCoeff k N)
  letI : IsNoetherian P := {}
  have closed : IsClosed W := i.isClosedEmbedding.isClosed_range
  have con : Topology.IsConstructible W :=
    Topology.isConstructible_compl.mp ((NoetherianSpace.isCompact _).isConstructible closed.isOpen_compl)
  have base : i ≫ Stacks.ProjectiveCohomology.projModelToSpec k N = Y ↘ Spec (.of k) := by
    rw [← Stacks.ProjectiveCohomology.projToSpecCoeff_eq_projModelToSpec]
    exact tri
  have dw : topologicalKrullDim W = d := (topologicalKrullDim_range_eq i).trans dim
  have large : 2 ≤ topologicalKrullDim (closure (Set.range i)) := by
    rw [i.isClosedEmbedding.isClosed_range.closure_eq,topologicalKrullDim_range_eq,dim]
    exact_mod_cast two
  obtain ⟨a,_,integral,_,drop⟩ := exists_projected_integral_hyperplane i base large W con
    (show 1 ≤ topologicalKrullDim W by rw [dw]; exact_mod_cast (show 1 ≤ d by omega))
  have properCut : hyperplaneSection i a ≠ ⊥ := by
    intro zero
    have support := coe_support_hyperplaneSection (φ := i) a
    rw [zero,Scheme.IdealSheafData.support_bot] at support
    have sub : W ⊆ ((Stacks.ProjectiveSpace.hyperplane (linearForm a)).support : Set P) := by
      rintro _ ⟨x,rfl⟩
      have mem : x ∈ ((⊤ : Closeds Y) : Set Y) := trivial
      rwa [support] at mem
    rw [Set.inter_eq_left.mpr sub,dw] at drop
    have bad : d + 1 = d := by exact_mod_cast drop
    omega
  let w := systemSection (pulledSystem i) a
  let t := Stacks.SheafOfModules.sectionsOfTop L (e.hom.app ⊤ w)
  have ev := Stacks.SheafOfModules.sectionsOfTop_eval_top L (e.hom.app ⊤ w)
  have eqn : zeroScheme Y L (t.eval (op ⊤)) = hyperplaneSection i a :=
    (congrArg (zeroScheme Y L) ev).trans
      ((Stacks.Divisors.zeroScheme_congr_iso e w).trans (zeroScheme_pulledSystem base a))
  have nz : t.eval (op ⊤) ≠ 0 := by
    intro zero
    exact properCut (eqn.symm.trans ((congrArg (zeroScheme Y L) zero).trans
      (AlgebraicGeometry.zeroScheme_zero (X := Y) L)))
  exact ⟨t,nz,isRegularSection_of_eval_top_ne_zero L t nz,eqn.symm ▸ integral⟩

end FanoThreefolds.PanelE.LowGenus
