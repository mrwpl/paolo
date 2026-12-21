import DelPezzo.MinimalReductionInvariant
import DelPezzo.MinimalReductionIteration

open AlgebraicGeometry MMP.Mori

universe u

namespace DelPezzo.CastelnuovoSurface

/-- Finiteness of numerical curve classes on the starting surface suffices to
construct a finite sequence of point blowdowns ending at a minimal surface. -/
theorem exists_minimal_pointChain_of_finiteDimensional {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] (A : CastelnuovoSurface k)
    (hfinite : FiniteDimensional ℝ (NumericalCurveClasses A.s)) :
    ∃ B, Relation.ReflTransGen PointStep A B ∧ Scheme.BirationalOver A.s B.s ∧ B.IsMinimal := by
  have acc := pointStep_accessible_of_decreasing_on
    (fun C : CastelnuovoSurface k => FiniteDimensional ℝ (NumericalCurveClasses C.s))
    (fun C => Module.finrank ℝ (NumericalCurveClasses C.s))
    pointStep_finiteDimensional_drop A hfinite
  obtain ⟨B, chain, hB⟩ := A.exists_minimal_pointChain_of_accessible acc
  exact ⟨B, chain, pointChain_birationalOver chain, hB⟩

end DelPezzo.CastelnuovoSurface
