import FanoThreefolds.NativeGenusSevenConstructionModel

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)

universe u
namespace FanoThreefolds.PanelE.GenusSeven.Spinor

noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
variable (k : Type u) [Field k]

abbrev ambient := (spinorIdeal k).subscheme
abbrev embedding := (spinorIdeal k).subschemeι
abbrev ambientBase := embedding k ≫ projToSpecCoeff k 15

end
end FanoThreefolds.PanelE.GenusSeven.Spinor
