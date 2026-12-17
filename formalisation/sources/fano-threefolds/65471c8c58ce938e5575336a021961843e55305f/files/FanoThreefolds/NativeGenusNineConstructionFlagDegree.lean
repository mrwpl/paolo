import FanoThreefolds.NativeGenusNineConstructionSmoothFlags
import FanoThreefolds.APIGenusEightConstructionUnit45

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open FanoThreefolds.PanelE.API20261208.GenusEight.Frame

universe u
namespace FanoThreefolds.PanelE.GenusNine.LinearAmbient
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
  ambientInv polInv MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k] {V Y : Scheme.{u}}
variable {b : V ⟶ Plane k} [IsClosedImmersion b] {j : Y ⟶ Plane k} {n d : ℕ}

/-- The top power of the hyperplane class is unchanged along a smooth flag,
including its last zero-dimensional member. The scheme on that last member
can therefore be used to compute the degree of the ambient scheme. -/
theorem SmoothFlag.degree (flag : SmoothFlag b n j d)
    (smooth : SmoothOfRelativeDimension n (b ≫ projToSpecCoeff k 14))
    (integral : IsIntegral V) (canonical : hasForms b n) (ne : Nonempty Y)
    (dimV : topologicalKrullDim V ≤ n) :
    ∃ dimY : topologicalKrullDim Y ≤ d, @power k _ Y j flag.closed d dimY = power b n dimV := by
  induction flag with
  | base => exact ⟨dimV, rfl⟩
  | @cut Z f d prev l sm ih =>
    let D := stepIdeal f l
    letI : IsClosedImmersion f := prev.closed
    letI : Nonempty D.subscheme := ne
    have neZ : Nonempty Z := ne.map D.subschemeι.base
    letI : IsIntegral Z := (prev.integral_forms smooth integral canonical (by omega) neZ).1
    letI : SheafOfModules.IsInvertible Z.sheaf.obj Z.ringCatSheaf.property (pol f 1) := polInv f 1
    letI := prev.smoothDim smooth
    letI := sm
    have dimD := topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field d
      (D.subschemeι ≫ f ≫ projToSpecCoeff k 14)
    obtain ⟨dimZ, eqn⟩ := ih neZ
    have reg := stepSection_regular f l (step_dimension_ne f l d)
    letI : Stacks.Divisors.IsEffectiveCartierDivisor D := by
      rw [show D = _ from (stepSection_cut f l).symm]
      exact (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection _ _ _).2 reg
    let e := invertibleSheafIsoZeroSchemeOfIsRegularSection (pol f 1) (stepSection f l) reg ≪≫
      eqToIso (congrArg Stacks.Divisors.divisorSheaf (stepSection_cut f l))
    have step := intersectionNumber_eq_of_isEffectiveCartierDivisor k (projToSpecCoeff k 14)
      f d dimZ (fun _ => twistingSheaf (polyGrading k 14) 1) D dimD.le e
    exact ⟨dimD.le, step.symm.trans eqn⟩

end FanoThreefolds.PanelE.GenusNine.LinearAmbient
