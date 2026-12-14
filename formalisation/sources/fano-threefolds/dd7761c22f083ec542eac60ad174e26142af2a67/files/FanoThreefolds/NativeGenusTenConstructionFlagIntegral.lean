import FanoThreefolds.NativeGenusTenConstructionAmbient
import FanoThreefolds.APIGenusEightConstructionUnit33
import FanoThreefolds.PanelGRegularCutNumerics
import FanoThreefolds.PanelGIntersectionRestriction

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
open FanoThreefolds.PanelG.RegularCut
universe u
namespace FanoThreefolds.PanelE.GenusTen.Adjoint
noncomputable section
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
  cutBaseInvertible cutTwistInvertible MvPolynomial.gradedAlgebra FanoThreefolds.recognitionDivisorInvertible
variable {k : Type u} [Field k] {X : Scheme.{u}} (j : X ⟶ Plane k) [IsClosedImmersion j]

theorem hyperplane_ample : Scheme.Modules.IsAmple X (cutTwist j 1) :=
  isAmple_pullback_of_isFinite j _ ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple _ _).2
    (Stacks.ProjectiveSpace.isAmple_twistingSheaf_one k 13))

theorem step_regular [IsIntegral X] (l : Lin k) (d : ℕ) [Nonempty (stepIdeal j l).subscheme]
    [SmoothOfRelativeDimension (d+1) (j ≫ projToSpecCoeff k 13)]
    [SmoothOfRelativeDimension d ((stepIdeal j l).subschemeι ≫ j ≫ projToSpecCoeff k 13)] :
    IsRegularSection _ _ (cutSection j ⟨1,l⟩) := by
  let D := stepIdeal j l
  have different : topologicalKrullDim D.subscheme ≠ topologicalKrullDim X := by
    rw [topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field d
      (D.subschemeι ≫ j ≫ projToSpecCoeff k 13),
      topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field (d+1) (j ≫ projToSpecCoeff k 13)]
    exact_mod_cast (show d ≠ d+1 by omega)
  apply isRegularSection_of_eval_top_ne_zero
  intro z
  have eqn : cutIdeal j ⟨1,l⟩ = D := cutIdeal_eq_comap j ⟨1,l⟩
  have bot : D = ⊥ := by
    rw [← eqn]
    change zeroScheme X (cutTwist j 1) ((cutSection j ⟨1,l⟩).eval (op ⊤)) = ⊥
    rw [z]; exact zeroScheme_zero _ _
  letI : IsIso D.subschemeι := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr
    ((Scheme.IdealSheafData.ker_subschemeι D).trans bot)
  exact different (IsHomeomorph.topologicalKrullDim_eq _ (Scheme.homeoOfIso (asIso D.subschemeι)).isHomeomorph)

theorem step_integral [IsIntegral X] (l : Lin k) (d : ℕ) (hd : 1 ≤ d)
    [Nonempty (stepIdeal j l).subscheme]
    [SmoothOfRelativeDimension (d+1) (j ≫ projToSpecCoeff k 13)]
    [SmoothOfRelativeDimension d ((stepIdeal j l).subschemeι ≫ j ≫ projToSpecCoeff k 13)] :
    IsIntegral (stepIdeal j l).subscheme := by
  let p := j ≫ projToSpecCoeff k 13
  let q := (stepIdeal j l).subschemeι ≫ p
  letI : IsProper p := inferInstanceAs (IsProper (j ≫ projToSpecCoeff k 13))
  letI := SmoothOfRelativeDimension.smooth (d+1) p
  have qSmooth : Smooth q := SmoothOfRelativeDimension.smooth d q
  have depth (x : X) (hx : IsClosed ({x} : Set X)) :
      (2 : ℕ∞) ≤ Module.depth (X.presheaf.stalk x) (IsLocalRing.maximalIdeal _) (X.presheaf.stalk x) := by
    letI := isRegularLocalRing_stalk_of_smooth_over_field p x
    have eqn := (IsRegularLocalRing.isRegular_and_isRegularLocalRing_quotient_and_isMaximalCohenMacaulay
      (X.presheaf.stalk x)).2
    change ((Module.depth (X.presheaf.stalk x) (IsLocalRing.maximalIdeal _) (X.presheaf.stalk x) : ℕ∞) :
      WithBot ℕ∞) = _ at eqn
    apply WithBot.coe_le_coe.mp
    rw [eqn, ← topologicalKrullDimAt_eq_krullDimOfRing_stalk k X p x hx,
      topologicalKrullDimAt_eq_of_smoothOfRelativeDimension_over_field (d+1) p]
    exact_mod_cast (show 2 ≤ d+1 by omega)
  have con : ConnectedSpace (cutIdeal j ⟨1,l⟩).subscheme :=
    Stacks.AmpleSectionConnected.connectedSpace_zeroScheme_of_isAmple k p (cutTwist j 1)
      (inst := cutTwistInvertible j 1) (hyperplane_ample j) (cutSection j ⟨1,l⟩) (step_regular j l d) depth
  have eqn : cutIdeal j ⟨1,l⟩ = stepIdeal j l := cutIdeal_eq_comap j ⟨1,l⟩
  have connected : ConnectedSpace (stepIdeal j l).subscheme :=
    (congrArg (fun D : X.IdealSheafData => ConnectedSpace D.subscheme) eqn).mp con
  exact @Stacks.Chow.isIntegral_of_connectedSpace_of_smooth k _ (stepIdeal j l).subscheme q
    qSmooth connected

theorem SmoothFlag.integral {G : Scheme.{u}} {b : G ⟶ Plane k} [IsClosedImmersion b] {r d : ℕ}
    {Y : Scheme.{u}} {i : Y ⟶ Plane k} (flag : SmoothFlag b r i d)
    (sm : SmoothOfRelativeDimension r (b ≫ projToSpecCoeff k 13)) (integ : IsIntegral G) :
    1 ≤ d → Nonempty Y → IsIntegral Y := by
  induction flag with
  | base => exact fun _ _ => integ
  | @cut Z f d prev l news ih =>
    intro pos ne
    letI := ne
    letI : Nonempty Z := ne.map (stepIdeal f l).subschemeι.base
    letI : IsClosedImmersion f := prev.closed
    letI : IsIntegral Z := ih (by omega) ‹Nonempty Z›
    letI := prev.smoothDim sm
    letI := news
    exact step_integral f l d pos

end
end FanoThreefolds.PanelE.GenusTen.Adjoint
