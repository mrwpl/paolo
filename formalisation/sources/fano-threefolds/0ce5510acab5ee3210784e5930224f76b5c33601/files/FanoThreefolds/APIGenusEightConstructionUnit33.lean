module
public import FanoThreefolds.APIGenusEightConstructionUnit32
public import StacksFrontier.AlgebraicGeometry.AmpleSectionConnected.Connected
public import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportSpecialization
public import StacksFrontier.AlgebraicGeometry.Variety.Smooth.RegularStalk
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.ClosedPoint
public import StacksFrontier.RingTheory.Regular.AscentAlongRegularRingHom

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
public section
universe u
namespace FanoThreefolds.PanelE.API20261208.GenusEight.Frame
variable {k : Type u} [Field k] {P : Scheme.{u}} (j : P ⟶ Plane k) [IsClosedImmersion j]
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

theorem step_dimension_ne (l : Lin k) (d : ℕ) [Nonempty P] [Nonempty (stepIdeal j l).subscheme] [SmoothOfRelativeDimension (d+1) (j ≫ projToSpecCoeff k 14)] [SmoothOfRelativeDimension d ((stepIdeal j l).subschemeι ≫ j ≫ projToSpecCoeff k 14)] : topologicalKrullDim (stepIdeal j l).subscheme ≠ topologicalKrullDim P := by
  rw [topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field d ((stepIdeal j l).subschemeι ≫ j ≫ projToSpecCoeff k 14),topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field (d+1) (j ≫ projToSpecCoeff k 14)]
  exact_mod_cast (show d ≠ d+1 by omega)

theorem step_integral [IsIntegral P] (l : Lin k) (d : ℕ) (pos : 1 ≤ d) [Nonempty (stepIdeal j l).subscheme] [SmoothOfRelativeDimension (d+1) (j ≫ projToSpecCoeff k 14)] [SmoothOfRelativeDimension d ((stepIdeal j l).subschemeι ≫ j ≫ projToSpecCoeff k 14)] : IsIntegral (stepIdeal j l).subscheme := by
  let p := j ≫ projToSpecCoeff k 14
  let q := (stepIdeal j l).subschemeι ≫ p
  letI : IsProper p := inferInstanceAs (IsProper (j ≫ projToSpecCoeff k 14))
  letI := SmoothOfRelativeDimension.smooth (d+1) p
  letI := SmoothOfRelativeDimension.smooth d q
  have dep (x : P) (hx : IsClosed ({x} : Set P)) : (2 : ℕ∞) ≤ Module.depth (P.presheaf.stalk x) (IsLocalRing.maximalIdeal _) (P.presheaf.stalk x) := by
    letI := isRegularLocalRing_stalk_of_smooth_over_field p x
    have eq := (IsRegularLocalRing.isRegular_and_isRegularLocalRing_quotient_and_isMaximalCohenMacaulay (P.presheaf.stalk x)).2
    change ((Module.depth (P.presheaf.stalk x) (IsLocalRing.maximalIdeal _) (P.presheaf.stalk x) : ℕ∞) : WithBot ℕ∞) = _ at eq
    apply WithBot.coe_le_coe.mp
    rw [eq,← topologicalKrullDimAt_eq_krullDimOfRing_stalk k P p x hx,topologicalKrullDimAt_eq_of_smoothOfRelativeDimension_over_field (d+1) p]
    exact_mod_cast (show 2 ≤ d+1 by omega)
  have con := Stacks.AmpleSectionConnected.connectedSpace_zeroScheme_of_isAmple k p (pol j 1) (inst := polInv j 1) (polAmple j) (stepSection j l) (stepSection_regular j l (step_dimension_ne j l d)) dep
  rw [stepSection_cut] at con
  exact Stacks.Chow.isIntegral_of_connectedSpace_of_smooth q

end FanoThreefolds.PanelE.API20261208.GenusEight.Frame
end
