import FanoThreefolds.NativeGenusNineConstructionModel

open AlgebraicGeometry MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)

universe u
namespace FanoThreefolds.PanelE.GenusNine.TestSlice

attribute [local instance] MvPolynomial.gradedAlgebra
variable (k : Type u) [Field k]

/-- Six specified hyperplanes in the primitive Plücker coordinates of the test slice. -/
noncomputable def rowForms : Fin 6 → polyGrading k 13 1 :=
  let x : Fin 14 → polyGrading k 13 1 := fun i => ⟨X i, isHomogeneous_X k i⟩
  ![x 1-x 13, x 4-x 13, x 6-x 13, x 7+x 0, x 10+x 0, x 12+x 0]

noncomputable abbrev sliceIdeal := lagrangianIdeal k ⊔ ⨆ i, hyperplaneIdeal k (rowForms k i)
noncomputable abbrev sliceScheme := (sliceIdeal k).subscheme
noncomputable abbrev inclusion := (sliceIdeal k).subschemeι

end FanoThreefolds.PanelE.GenusNine.TestSlice
