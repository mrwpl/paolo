import FanoThreefolds.NativeGenusNineConstructionCoordinateInclusion
import FanoThreefolds.APIGenusEightConstructionUnit38

open AlgebraicGeometry CategoryTheory
open Stacks.SheafOfModules (pullbackPicardHom_comp_apply)
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
open FanoThreefolds.PanelE.API20261208.GenusEight (twistHom)
open FanoThreefolds.PanelE.API20261208.GenusEight.Frame
universe u
namespace FanoThreefolds.PanelE.GenusNine.LinearAmbient

variable {k : Type u} [Field k] {V : Scheme.{u}}

/-- A flag on the given source, indexed by actual relative dimension. The
hyperplanes can be changed by row operations without changing the last member. -/
inductive SmoothFlag (b : V ⟶ Plane k) (ambientDim : ℕ) :
    ∀ {Y : Scheme.{u}}, (Y ⟶ Plane k) → ℕ → Prop where
  | base : SmoothFlag b ambientDim b ambientDim
  | cut {Y : Scheme.{u}} {a : Y ⟶ Plane k} {d : ℕ} (prev : SmoothFlag b ambientDim a (d+1))
      (l : Lin k) (smooth : SmoothOfRelativeDimension d ((stepIdeal a l).subschemeι ≫ a ≫ projToSpecCoeff k 14)) :
      SmoothFlag b ambientDim ((stepIdeal a l).subschemeι ≫ a) d

variable {b : V ⟶ Plane k} {ambientDim d : ℕ} {Y : Scheme.{u}} {a : Y ⟶ Plane k}

theorem SmoothFlag.closed (h : SmoothFlag b ambientDim a d) [IsClosedImmersion b] :
    IsClosedImmersion a := by
  induction h with
  | base => infer_instance
  | cut _ _ _ ih =>
    letI := ih
    infer_instance

theorem SmoothFlag.smoothDim (h : SmoothFlag b ambientDim a d)
    (sm : SmoothOfRelativeDimension ambientDim (b ≫ projToSpecCoeff k 14)) :
    SmoothOfRelativeDimension d (a ≫ projToSpecCoeff k 14) := by
  cases h with
  | base => exact sm
  | cut _ _ s => rwa [Category.assoc]

theorem SmoothFlag.integral_forms (h : SmoothFlag b ambientDim a d)
    [IsClosedImmersion b] (sm : SmoothOfRelativeDimension ambientDim (b ≫ projToSpecCoeff k 14))
    (integ : IsIntegral V) (can : hasForms b ambientDim) :
    1 ≤ d → Nonempty Y → IsIntegral Y ∧ hasForms a d := by
  induction h with
  | base => exact fun _ _ => ⟨integ, can⟩
  | @cut Z f d prev l news ih =>
    intro hd hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    let D := stepIdeal f l
    letI : IsClosedImmersion f := prev.closed
    letI : Nonempty D.subscheme := hn
    letI : Nonempty Z := hn.map D.subschemeι.base
    obtain ⟨oldI, oldW⟩ := ih (by omega) ‹Nonempty Z›
    letI := oldI
    letI := prev.smoothDim sm
    letI := news
    have i := step_integral f l (m+1) (by omega)
    have reg := stepSection_regular f l (step_dimension_ne f l (m+1))
    obtain ⟨w⟩ := step_forms f (f ≫ projToSpecCoeff k 14) (stepSection f l) reg D
      (stepSection_cut f l) m _ oldW.some
    refine ⟨i, ?_⟩
    unfold hasForms
    rw [Category.assoc, show (2 : ℤ) - (↑(m+1) : ℤ) = 2 - (↑(m+2) : ℤ) + 1 by omega]
    exact ⟨w⟩

/-- Propagate the actual Picard group along the flag, using the public
intermediate-cohomology and Cartier restriction results on each parent. -/
theorem SmoothFlag.picard_surjective [CharZero k] (h : SmoothFlag b ambientDim a d)
    [IsClosedImmersion b] (sm : SmoothOfRelativeDimension ambientDim (b ≫ projToSpecCoeff k 14))
    (integ : IsIntegral V) (can : hasForms b ambientDim) (baseGen : Function.Surjective (twistHom b)) :
    3 ≤ d → Nonempty Y → Function.Surjective (twistHom a) := by
  induction h with
  | base => exact fun _ _ => baseGen
  | @cut Z i d prev l news ih =>
    intro hd hn
    let D := stepIdeal i l
    let s := i ≫ projToSpecCoeff k 14
    letI : Nonempty D.subscheme := hn
    letI : Nonempty Z := hn.map D.subschemeι.base
    letI : IsClosedImmersion i := prev.closed
    obtain ⟨oldI, oldW⟩ := prev.integral_forms sm integ can (by omega) ‹Nonempty Z›
    letI := oldI
    letI : SmoothOfRelativeDimension (d+1) s := prev.smoothDim sm
    letI := news
    letI : IsProjectiveVariety k s := embedded_projective i
    letI : IsProper (projToSpecCoeff k 14) := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 14
    letI : IsProper s := inferInstanceAs (IsProper (i ≫ projToSpecCoeff k 14))
    letI : IsProperVariety k s := IsProperVariety.mk
    letI := SmoothOfRelativeDimension.smooth (d+1) s
    have dim := topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field (d+1) s
    have reg := stepSection_regular i l (step_dimension_ne i l d)
    letI : Stacks.Divisors.IsEffectiveCartierDivisor D := by
      rw [show D = _ from (stepSection_cut i l).symm]
      exact (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection _ _ _).2 reg
    let e := invertibleSheafIsoZeroSchemeOfIsRegularSection (pol i 1) (stepSection i l) reg ≪≫
      eqToIso (congrArg Stacks.Divisors.divisorSheaf (stepSection_cut i l))
    have parent := ih (by omega) ‹Nonempty Z›
    have low : (3 : WithBot ℕ∞) ≤ topologicalKrullDim Z := by
      rw [dim]
      exact_mod_cast (show 3 ≤ d+1 by omega)
    have restr := FanoThreefolds.PanelB.section_cartier_picard_surjective s low D
      (Scheme.Modules.isAmple_of_iso e (polAmple i)) (intermediate i s dim parent (by omega) oldW.some)
    intro c
    obtain ⟨z, rfl⟩ := restr c
    obtain ⟨n, rfl⟩ := parent z
    exact ⟨n, pullbackPicardHom_comp_apply _ _ _⟩

end FanoThreefolds.PanelE.GenusNine.LinearAmbient
