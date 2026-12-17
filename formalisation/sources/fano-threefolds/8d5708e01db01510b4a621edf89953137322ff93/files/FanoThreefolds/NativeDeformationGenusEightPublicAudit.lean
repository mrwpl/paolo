import FanoThreefolds

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)

universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds.PanelE.API20261208.GenusEight

example : GenusEightConstructionStatement.{u} := genusEightConstructionStatement_proved.{u}

/-- The public theorem on the supplied scheme, with both groups of defining equations,
the restricted twists, the two intersection numbers and the integral index written out. -/
example :
    ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
      (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 14)) [IsClosedImmersion j]
      (L : Fin 5 → polyGrading k 14 1), LinearIndependent k L →
      j.ker = (⨆ q : Fin 15, formIdeal k 2 (pluckerQuadrics k q)) ⊔
        (⨆ t : Fin 5, formIdeal k 1 (L t)) →
      Smooth (j ≫ projToSpecCoeff k 14) → topologicalKrullDim X = 3 →
      let s := j ≫ projToSpecCoeff k 14
      let H := (Scheme.Modules.pullback j).obj (twistingSheaf (polyGrading k 14) 1)
      let ω := Scheme.Hom.relativeDifferentialForms s 3
      let A := Stacks.SheafOfModules.dualSheaf X.presheaf X.ringCatSheaf.2 ω
      IsProjectiveVariety k s ∧ Smooth s ∧ IsIntegral X ∧
        ∃ (dim : topologicalKrullDim X = 3) (_ : IsProper s)
          (_ : Stacks.Ample.IsInvertibleModule X H)
          (_ : Stacks.Ample.IsInvertibleModule X ω)
          (hA : Stacks.Ample.IsInvertibleModule X A),
          Nonempty (ω ≅ (Scheme.Modules.pullback j).obj (twistingSheaf (polyGrading k 14) (-1))) ∧
          Nonempty (A ≅ H) ∧ Scheme.Modules.IsAmple X H ∧ Scheme.Modules.IsAmple X A ∧
          selfIntersectionNumber k s (𝟙 X) 3 dim.le H = 14 ∧
          selfIntersectionNumber k s (𝟙 X) 3 dim.le A = 14 ∧
          (∀ g : ℤ, selfIntersectionNumber k s (𝟙 X) 3 dim.le A = 2 * g - 2 ↔ g = 8) ∧
          ∃ hH : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H,
            Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H hH)) ∧
            MMP.Mori.picardNumber s = 1 ∧
            IsGreatest {r : ℤ | 0 < r ∧ ∃ c : X.picardGroup,
              X.picardClass A
                ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 hA) = r • c} 1 :=
  genusEightConstructionStatement_proved.{u}

#print axioms FanoThreefolds.PanelE.API20261208.GenusEight.genusEightConstructionStatement_proved
#print axioms FanoThreefolds.PanelE.API20261208.GenusEight.Frame.model_of_cube
#print axioms FanoThreefolds.PanelE.API20261208.GenusEight.Frame.regular_power
#print axioms FanoThreefolds.PanelE.API20261208.GenusEight.TestSlice.ambient_degree_fourteen

end FanoThreefolds.PanelE.API20261208.GenusEight
