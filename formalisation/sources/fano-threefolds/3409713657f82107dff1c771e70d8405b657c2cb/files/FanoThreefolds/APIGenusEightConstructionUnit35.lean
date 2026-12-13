module
public import FanoThreefolds.APIGenusEightConstructionUnit32
public import StacksFrontier.AlgebraicGeometry.Divisors.ConormalZeroScheme
public import StacksFrontier.AlgebraicGeometry.Conormal.AdjunctionFormula
public import StacksFrontier.AlgebraicGeometry.ProjEulerSequence.ZeroTwist
public import StacksFrontier.AlgebraicGeometry.ExternalTensorPullback.Basic

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open ProjectiveSpectrum.Proj (twistingSheaf)
@[expose] public section
universe u
namespace FanoThreefolds.PanelE.API20261208.GenusEight.Frame
@[instance_reducible] noncomputable local instance tensor (X : Scheme.{u}) : MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property
attribute [local instance] MvPolynomial.gradedAlgebra polInv ambientInv
variable {k : Type u} [Field k] {P : Scheme.{u}} (j : P ⟶ Plane k)
local instance stepPolInv (a : ℤ) : AlgebraicGeometry.SheafOfModules.IsInvertible P.sheaf.obj P.ringCatSheaf.property (pol j a) := polInv j a

noncomputable def polMul (a b c : ℤ) (h : a+b=c) : pol j a ⊗ pol j b ≅ pol j c :=
  (Stacks.Tag01VSPullbackTensor.schemePullbackTensorIso j _ _).symm ≪≫
    (Scheme.Modules.pullback j).mapIso (Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.twistMultiplicationIso
      (polyGrading k 14) (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 14) a b ≪≫ eqToIso (congrArg (twistingSheaf (polyGrading k 14)) h))
noncomputable def polZero : pol j 0 ≅ 𝟙_ P.Modules :=
  (Scheme.Modules.pullback j).mapIso (Stacks.AlgebraicGeometry.ProjEulerSequence.twistingSheafZeroIsoUnit (polyGrading k 14)) ≪≫ pullbackObjUnitIsoUnit j

noncomputable abbrev forms {S Z : Scheme.{u}} (s : Z ⟶ S) (d : ℕ) :=
  Scheme.Modules.exteriorPower (Scheme.Hom.relativeDifferentials s) (d : ℤ)

/-- Determinant calculation, using the regular hyperplane section in P¹⁴. -/
theorem step_forms (s : P ⟶ Spec (.of k)) (t : (pol j 1).sections) (regular : IsRegularSection _ _ t)
    (D : P.IdealSheafData) (cut : zeroScheme P (pol j 1) (t.eval (op ⊤)) = D)
    (m : ℕ) [SmoothOfRelativeDimension (m+2) s] [SmoothOfRelativeDimension (m+1) (D.subschemeι ≫ s)]
    (a : ℤ) (up : forms s (m+2) ≅ pol j a) : Nonempty (forms (D.subschemeι ≫ s) (m+1) ≅ pol (D.subschemeι ≫ j) (a+1)) := by
  subst D
  let i := (zeroScheme P (pol j 1) (t.eval (op ⊤))).subschemeι
  let W := forms (i ≫ s) (m+1)
  let V := pol (i ≫ j)
  let pb (b : ℤ) := (Scheme.Modules.pullbackComp i j).app (twistingSheaf (polyGrading k 14) b)
  let con := conormalShortComplexX₁ZeroSchemeIso P (pol j 1) t (pol j (-1)) (polMul j (-1) 1 0 (by decide) ≪≫ polZero j) regular s
  let adj : V a ≅ V (-1) ⊗ W :=
    (pb a).symm ≪≫ (Scheme.Modules.pullback i).mapIso up.symm ≪≫
      Stacks.Conormal.pullbackExteriorPowerIsoConormalTensor i s m ≪≫ whiskerRightIso (con ≪≫ pb (-1)) W
  let ev := polMul (i ≫ j) 1 (-1) 0 (by decide) ≪≫ polZero (i ≫ j)
  exact ⟨(λ_ W).symm ≪≫ whiskerRightIso ev.symm W ≪≫ α_ (V 1) (V (-1)) W ≪≫
    whiskerLeftIso (V 1) adj.symm ≪≫ polMul (i ≫ j) 1 a (a+1) (by omega)⟩
end FanoThreefolds.PanelE.API20261208.GenusEight.Frame
end
