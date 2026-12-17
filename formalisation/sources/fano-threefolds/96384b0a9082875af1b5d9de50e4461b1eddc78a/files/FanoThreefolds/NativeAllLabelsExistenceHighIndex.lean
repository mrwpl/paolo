import FanoThreefolds.NativeAllLabelsExistenceAdapters
import FanoThreefolds.PanelGProjectiveSpaceNumbers
import FanoThreefolds.PanelGQuadricExistence
import FanoThreefolds.PanelGQuadricNumbers

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
universe u
namespace FanoThreefolds.PanelF.AllLabelsExistence
attribute [local instance] MvPolynomial.gradedAlgebra

variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]

/-- The polynomial projective space with its given structure morphism. -/
theorem projective_realizes : Realizes (projToSpecCoeff k 3) 4 1 := by
  obtain ⟨v,sm,_,dim,_,_,_,a,_,_,amp,_,vol,h,_,rho,root,bound⟩ :=
    (PanelG.projectiveThreeSpaceExistence_proved k).2
  exact realizes_of_exact (projToSpecCoeff k 3) 4 1 v sm dim a amp rho
    (vol.trans (by decide)) (greatest_of_power a h (r := 4) (by decide) root bound)

/-- The diagonal smooth quadric carries its restricted hyperplane class. -/
theorem quadric_realizes :
    ∃ F : polyGrading k 4 2, F.val ≠ 0 ∧
      Realizes ((PanelG.quadricThreefoldIdeal k F).subschemeι ≫ projToSpecCoeff k 4) 3 2 := by
  obtain ⟨F,_,nz,_,smooth⟩ := PanelG.smoothQuadricThreefoldExistence_proved k
  let I := PanelG.quadricThreefoldIdeal k F
  obtain ⟨v,sm,_,dim,_,_,_,a,_,_,amp,_,vol,h,_,rho,root,bound⟩ :=
    PanelG.smoothQuadricThreefold_proved k _ I.subschemeι F nz I.ker_subschemeι smooth
  exact ⟨F,nz,realizes_of_exact (I.subschemeι ≫ projToSpecCoeff k 4) 3 2 v sm dim a amp rho
    (vol.trans (by decide)) (greatest_of_power a h (r := 3) (by decide) root bound)⟩

theorem highIndexModels_proved : HighIndexModels k :=
  ⟨projective_realizes k, quadric_realizes k⟩

end FanoThreefolds.PanelF.AllLabelsExistence
