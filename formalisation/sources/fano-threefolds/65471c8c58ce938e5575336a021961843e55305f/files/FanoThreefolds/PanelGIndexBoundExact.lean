import FanoThreefolds.PanelGIndexBoundTarget
import FanoThreefolds.PanelBIndexTwoGenerator

open CategoryTheory AlgebraicGeometry

universe u
namespace FanoThreefolds.PanelG

/-- The positive exponent of the integral Picard generator is attained. Every
other positive divisor of the anticanonical class divides that exponent in ℤ. -/
theorem exactIndexBound_of_primitive (bound : PrimitiveFanoIndexBoundStatement.{u}) :
    RankOneFanoExactIndexBoundStatement.{u} := by
  intro k _ _ _ X s _ _ hd _ hA ampA rho
  obtain ⟨H, hH, ample, gen, r, hr, root⟩ :=
    PanelB.DegreeBound.rankOneFanoPrimitiveGeneratorStatement_proved k X s hd ampA rho
  letI : Stacks.Ample.IsInvertibleModule X H :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ H).1 hH
  have coeff := (tensorPowerIso_iff_picardClass_eq_zsmul _ H hA hH r).1 root
  refine ⟨r, ⟨⟨hr, X.picardClass H hH, coeff⟩, ?_⟩,
    bound k X s hd H hH ampA rho ample gen r hr root⟩
  rintro n ⟨_, L, hL⟩
  obtain ⟨m, hm⟩ := gen.surjective L
  change m • X.picardClass H hH = L at hm
  apply Int.le_of_dvd hr
  refine ⟨m, gen.injective ?_⟩
  change r • X.picardClass H hH = (n * m) • X.picardClass H hH
  rw [mul_zsmul, hm, ← coeff]
  exact hL

end FanoThreefolds.PanelG
