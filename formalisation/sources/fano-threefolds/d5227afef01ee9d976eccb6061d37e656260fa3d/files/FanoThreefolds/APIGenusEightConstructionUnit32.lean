module
public import FanoThreefolds.APIGenusEightConstructionUnit28
public import StacksFrontier.AlgebraicGeometry.ProjTwistRank.Basic
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemePullback.Basic
public import StacksFrontier.AlgebraicGeometry.Divisors.InvertibleSheafPullback
public import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionIntegral
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.AmpleTwistingSheaf
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.FiniteDominant
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.HypersurfaceCohomology

open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj (degreeSection twistingSheaf)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
@[expose] public section
universe u
namespace FanoThreefolds.PanelE.API20261208.GenusEight.Frame
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type u} [Field k] {P : Scheme.{u}} (j : P ⟶ Plane k)

noncomputable abbrev pol (a : ℤ) := (Scheme.Modules.pullback j).obj (twistingSheaf (polyGrading k 14) a)

theorem ambientInv (k : Type u) [Field k] (a : ℤ) : Stacks.Ample.IsInvertibleModule (Plane k) (twistingSheaf (polyGrading k 14) a) :=
  Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf _ (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 14) a
attribute [local instance] ambientInv

theorem polInv (a : ℤ) : Stacks.Ample.IsInvertibleModule P (pol j a) := isInvertible_pullbackObj j _
attribute [local instance] polInv

local instance rawInv (a : ℤ) : AlgebraicGeometry.SheafOfModules.IsInvertible P.sheaf.obj P.ringCatSheaf.property (pol j a) := polInv j a

theorem polAmple [IsClosedImmersion j] : Scheme.Modules.IsAmple P (pol j 1) := isAmple_pullback_of_isFinite j _ ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple _ _).2 (Stacks.ProjectiveSpace.isAmple_twistingSheaf_one k 14))

noncomputable abbrev rowIdeal (l : Lin k) := zeroScheme (Plane k) (twistingSheaf (polyGrading k 14) 1) (degreeSection (polyGrading k 14) 1 l)
noncomputable abbrev stepIdeal (l : Lin k) := (rowIdeal l).comap j
noncomputable def stepSection (l : Lin k) : (pol j 1).sections := Stacks.SheafOfModules.sectionsOfTop _ (pullbackGlobalSections j (twistingSheaf (polyGrading k 14) 1) (degreeSection (polyGrading k 14) 1 l))

theorem stepSection_cut (l : Lin k) : zeroScheme P (pol j 1) ((stepSection j l).eval (op ⊤)) = stepIdeal j l := by
  let T := twistingSheaf (polyGrading k 14) 1
  let t := degreeSection (polyGrading k 14) 1 l
  have eval : (stepSection j l).eval (op ⊤) = pullbackGlobalSections j T t := Stacks.SheafOfModules.sectionsOfTop_eval_top _ _
  exact (congrArg (zeroScheme P (pol j 1)) eval).trans (Stacks.Divisors.zeroScheme_pullback j T t)

theorem stepSection_regular [IsIntegral P] (l : Lin k) (different : topologicalKrullDim (stepIdeal j l).subscheme ≠ topologicalKrullDim P) : IsRegularSection _ _ (stepSection j l) := by
  apply isRegularSection_of_eval_top_ne_zero
  intro z
  let D := stepIdeal j l
  have bot : D = ⊥ := by
    rw [show D = _ from (stepSection_cut j l).symm,z]
    exact zeroScheme_zero P (pol j 1)
  letI : IsIso D.subschemeι := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr ((Scheme.IdealSheafData.ker_subschemeι D).trans bot)
  exact different (IsHomeomorph.topologicalKrullDim_eq _ (Scheme.homeoOfIso (asIso D.subschemeι)).isHomeomorph)

end FanoThreefolds.PanelE.API20261208.GenusEight.Frame
end
