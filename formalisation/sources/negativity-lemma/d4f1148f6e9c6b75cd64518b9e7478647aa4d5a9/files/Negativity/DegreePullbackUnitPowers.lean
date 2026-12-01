import Negativity.DegreePullbackUnitProducts
import Negativity.DegreePullbackUnitGroup
import Negativity.DegreeCartierPowers
import Negativity.DegreeCechGenericDivisor

/-! Powers of actual Cartier transition units commute with pullback to an
integral curve, even if the divisor's local equation vanishes on that curve. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem pullbackRegularUnitAt_pow
    {Y C : Scheme.{u}} [IsIntegral Y] [IsIntegral C]
    (i : C ⟶ Y) (c : C)
    (h : Y.functionField) (hu : IsRegularUnitAt h (i.base c))
    (n : ℕ) :
    pullbackRegularUnitAt i c (h ^ n) (hu.pow n) =
      (pullbackRegularUnitAt i c h hu) ^ n := by
  induction n with
  | zero =>
      simp only [pow_zero]
      exact pullbackRegularUnitAt_one i c _
  | succ n ih =>
      have hmul := pullbackRegularUnitAt_mul i c (h ^ n) h
        (hu.pow n) hu ((hu.pow n).mul hu)
      calc
        pullbackRegularUnitAt i c (h ^ (n + 1)) (hu.pow (n + 1)) =
            pullbackRegularUnitAt i c (h ^ n * h) ((hu.pow n).mul hu) :=
              pullbackRegularUnitAt_congr i c (pow_succ h n) _ _
        _ = pullbackRegularUnitAt i c (h ^ n) (hu.pow n) *
              pullbackRegularUnitAt i c h hu := hmul
        _ = (pullbackRegularUnitAt i c h hu) ^ (n + 1) := by
              rw [ih, pow_succ]

/-- The pulled Cartier transition of an honest positive multiple is the
corresponding power of the original transition. -/
theorem CartierPresentation.nsmul_transitionPullback
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] {D : QWeilDivisor Y}
    (P : CartierPresentation D) (n : ℕ) (i : C ⟶ Y) (c : C)
    (y y' : Y) (hy : i.base c ∈ P.chart y)
    (hy' : i.base c ∈ P.chart y') :
    (P.nsmul n).transitionPullback i c y y' hy hy' =
      (P.transitionPullback i c y y' hy hy') ^ n := by
  simpa only [CartierPresentation.transitionPullback,
      CartierPresentation.nsmul, div_pow] using
    pullbackRegularUnitAt_pow i c (P.equation y / P.equation y')
      (P.transition y y' (i.base c) hy hy') n

/-- The Čech order of the pulled positive Cartier multiple scales by that
integer, pointwise on every locally Noetherian integral curve. -/
theorem CartierPresentation.nsmul_curveCechOrderFrom
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] [IsLocallyNoetherian C] {D : QWeilDivisor Y}
    (P : CartierPresentation D) (n : ℕ) (i : C ⟶ Y)
    (y₀ : Y) (h₀ : i.base (genericPoint C) ∈ P.chart y₀)
    (c : C) :
    (P.nsmul n).curveCechOrderFrom i y₀ h₀ c =
      n • P.curveCechOrderFrom i y₀ h₀ c := by
  unfold CartierPresentation.curveCechOrderFrom
  let hy := P.generic_mem_chart_of_mem i c (i.base c)
    (P.mem_chart (i.base c))
  have ht := P.nsmul_transitionPullback n i (genericPoint C)
    y₀ (i.base c) h₀ hy
  have ho := congrArg (fun t : C.functionField => C.ord t c) ht
  have hp := schemeOrd_pow C _
    (P.transitionPullback_ne_zero i (genericPoint C) y₀ (i.base c) h₀ hy) n c
  simpa [CartierPresentation.nsmul] using ho.trans hp

/-- The genuine pulled Čech Weil divisor scales under a positive Cartier
multiple; this is stronger than merely scaling its numeric degree. -/
theorem CartierPresentation.nsmul_curveCechDivisorFrom
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] [IsNoetherian C] {D : QWeilDivisor Y}
    (P : CartierPresentation D) (n : ℕ) (i : C ⟶ Y)
    (y₀ : Y) (h₀ : i.base (genericPoint C) ∈ P.chart y₀) :
    (P.nsmul n).curveCechDivisorFrom i y₀ h₀ =
      n • P.curveCechDivisorFrom i y₀ h₀ := by
  ext c
  have h := P.nsmul_curveCechOrderFrom n i y₀ h₀ c
  have h' := congrArg (fun z : ℤ => (z : ℚ)) h
  simpa [CartierPresentation.curveCechDivisorFrom] using h'

/-- Scaling the presentation scales the residue-weighted degree of the
pulled Cartier cocycle on a proper curve. -/
theorem CartierPresentation.nsmul_curveCechDegreeFrom
    {k : Type u} [Field k]
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] [IsNoetherian C] {D : QWeilDivisor Y}
    (P : CartierPresentation D) (n : ℕ) (i : C ⟶ Y)
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (y₀ : Y) (h₀ : i.base (genericPoint C) ∈ P.chart y₀) :
    curveWeilDegree sC ((P.nsmul n).curveCechDivisorFrom i y₀ h₀) =
      n • curveWeilDegree sC (P.curveCechDivisorFrom i y₀ h₀) := by
  rw [P.nsmul_curveCechDivisorFrom, curveWeilDegree_nsmul]

end Negativity
