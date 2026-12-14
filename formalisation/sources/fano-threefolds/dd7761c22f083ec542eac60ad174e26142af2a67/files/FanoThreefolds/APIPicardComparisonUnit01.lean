import FanoThreefolds.APIPicardComparisonTarget
import FanoThreefolds.CubicNumericalPicard

open AlgebraicGeometry CategoryTheory
open MMP.Mori (ProperCurve OneCycle NumericalCurveClasses numericalDivisorGroup)

universe u
namespace FanoThreefolds.PanelG.API20261208

variable {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProper s]
  (H : X.Modules) [hH : Stacks.Ample.IsInvertibleModule X H]

/-- The integer relating two Picard classes also relates their degree forms on the
quotient of real one-cycles by numerical equivalence. -/
theorem numericalDegree_of_picardClass_eq_zsmul (L : X.Modules)
    [hL : Stacks.Ample.IsInvertibleModule X L] (n : ℤ)
    (coeff : X.picardClass L hL = n • X.picardClass H hH) :
    NumericalCurveClasses.degree s L = n • NumericalCurveClasses.degree s H := by
  apply LinearMap.ext
  intro z
  obtain ⟨Z, rfl⟩ := OneCycle.numericalClass_surjective s z
  simp only [LinearMap.smul_apply, zsmul_eq_mul, NumericalCurveClasses.degree_numericalClass]
  exact oneCycle_degree_of_picardClass_eq_zsmul s H L n coeff Z

/-- For an integral Picard generator, the additive closure in the definition of
the numerical divisor group consists of the integer multiples of its degree form. -/
theorem numericalDivisorGroup_eq_zmultiples_degree
    (gen : Function.Surjective (zmultiplesHom X.picardGroup (X.picardClass H hH))) :
    numericalDivisorGroup s = AddSubgroup.zmultiples (NumericalCurveClasses.degree s H) := by
  apply le_antisymm
  · rw [numericalDivisorGroup, AddSubgroup.closure_le]
    rintro _ ⟨L, hL, rfl⟩
    letI := hL
    obtain ⟨n, hn⟩ := gen (X.picardClass L hL)
    exact ⟨n, (numericalDegree_of_picardClass_eq_zsmul s H L n hn.symm).symm⟩
  · exact AddSubgroup.zmultiples_le.mpr (NumericalCurveClasses.degree_mem_numericalDivisorGroup s H)

/-- Evaluation on a proper curve witnesses nonvanishing of the ample degree form. -/
theorem numericalDegree_ne_zero_of_ample (C : ProperCurve s) (ample : Scheme.Modules.IsAmple X H) :
    NumericalCurveClasses.degree s H ≠ 0 := by
  intro hz
  have zeroDegree : (C.degree k H : ℝ) = 0 := calc
    _ = NumericalCurveClasses.degree s H (OneCycle.numericalClass s (C.cycle ℝ)) :=
      (OneCycle.degree_cycle ℝ H C).symm
    _ = 0 := by rw [hz]; rfl
  exact (properCurve_degree_pos_of_ample s H C ample).ne' (by exact_mod_cast zeroDegree)

end FanoThreefolds.PanelG.API20261208
