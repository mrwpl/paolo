import FanoThreefolds.NativeAllLabelsExistenceAdapters
import FanoThreefolds.SexticFamilyProof
import FanoThreefolds.DoubleSolidConverse
import FanoThreefolds.CubicFamilyAssembly
import FanoThreefolds.QuadricsDiagonalSmooth
import FanoThreefolds.QuadricsConstruction
import FanoThreefolds.PanelBParameterLocus
import FanoThreefolds.PanelBSuppliedGrassmannianSection

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
universe u
namespace FanoThreefolds.PanelF.AllLabelsExistence
attribute [local instance] MvPolynomial.gradedAlgebra

variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
attribute [local instance] MvPolynomial.weightedGradedAlgebra FanoThreefolds.doubleSolidCyclicLineInvertible

theorem weighted_realizes :
    ∃ F : PanelB.DegreeOne.SexticEquation k, PanelB.DegreeOne.SexticAdmissible F ∧
      Realizes F.toSpec 2 1 := by
  obtain ⟨W,_,U,_,_,⟨c,inside⟩,test,fibres⟩ :=
    PanelB.DegreeOne.weightedSexticParameterOpenStatement_proved k
  let F := W.map (MvPolynomial.aeval c).toRingHom
  have adm : PanelB.DegreeOne.SexticAdmissible F := (test c).mp inside
  obtain ⟨v,sm,_,dim,_,_,_,a,_,_,_,amp,_,vol,h,_,rho,root,bound⟩ := fibres c adm
  exact ⟨F,adm,realizes_of_exact F.toSpec 2 1 v sm dim a amp rho
    (vol.trans (by decide)) (greatest_of_power a h (r := 2) (by decide) root bound)⟩

theorem quartic_cover_realizes :
    ∃ F : polyGrading k 3 4, F.val ≠ 0 ∧ IsSmoothQuarticBranch F ∧
      Realizes (quarticDoubleProjection F ≫ projToSpecCoeff k 3) 2 2 := by
  let F := AlgebraicGeometry.FermatQuartic.fermatPolynomial k
  obtain ⟨nz,smooth,_,_⟩ := fermatQuarticDoubleSolidExistenceStatement_proved k
  obtain ⟨v,sm,_,dim,_,_,_,a,_,_,_,amp,_,vol,h,_,rho,root,bound⟩ :=
    (fermatQuarticDoubleSolid_invariants k).2
  exact ⟨F,nz,smooth,realizes_of_exact (quarticDoubleProjection F ≫ projToSpecCoeff k 3)
    2 2 v sm dim a amp rho (vol.trans (by decide))
    (greatest_of_power a h (r := 2) (by decide) root bound)⟩

theorem cubic_realizes :
    ∃ F : polyGrading k 4 3, F.val ≠ 0 ∧
      Realizes ((cubicIdeal k F).subschemeι ≫ projToSpecCoeff k 4) 2 3 := by
  obtain ⟨U,⟨F,t,ht,inside⟩,_,_,fibres⟩ :=
    PanelB.CubicFamily.cubicParameterFamilyStatement_proved k
  have nz : F.val ≠ 0 := by
    intro hz
    apply ht
    change F.val.coeff t.2.val = 0
    rw [hz, MvPolynomial.coeff_zero, Finsupp.zero_apply]
  have model : PanelB.CubicFamily.FiberInvariants F := ((fibres k F nz).2 t ht).2.2.1 inside
  obtain ⟨geom,_,rho,h,root,bound⟩ := model
  obtain ⟨v,sm,_,dim,_,_,_,a,_,_,_,amp,_,vol⟩ := geom
  exact ⟨F,nz,realizes_of_exact ((cubicIdeal k F).subschemeι ≫ projToSpecCoeff k 4)
    2 3 v sm dim a amp rho (vol.trans (by decide))
    (greatest_of_power a h (r := 2) (by decide) root bound)⟩

theorem two_quadrics_realize :
    ∃ F G : polyGrading k 5 2, IsRegularQuadricPair F G ∧
      Realizes ((quadricIdeal k F ⊔ quadricIdeal k G).subschemeι ≫ projToSpecCoeff k 5) 2 4 := by
  obtain ⟨F,G,reg,_,smooth⟩ := smoothTwoQuadricsExistenceStatement_proved k
  let I := quadricIdeal k F ⊔ quadricIdeal k G
  obtain ⟨v,sm,_,dim,_,_,_,a,_,_,_,amp,_,vol,h,_,rho,root,bound⟩ :=
    smoothTwoQuadricsStatement_proved k _ I.subschemeι F G reg I.ker_subschemeι smooth
  exact ⟨F,G,reg,realizes_of_exact (I.subschemeι ≫ projToSpecCoeff k 5) 2 4 v sm dim a amp rho
    (vol.trans (by decide)) (greatest_of_power a h (r := 2) (by decide) root bound)⟩

theorem plucker_realizes :
    ∃ L : Fin 3 → polyGrading k 9 1, LinearIndependent k L ∧
      Realizes ((PanelB.linearSectionIdeal k L).subschemeι ≫ projToSpecCoeff k 9) 2 5 := by
  obtain ⟨U,⟨c,inside⟩,test⟩ := PanelB.degreeFiveParameterOpenStatement_proved k
  let L := PanelB.coefficientLinearForms k c
  let I := PanelB.linearSectionIdeal k L
  obtain ⟨ind,smooth,d⟩ := (test c).mp inside
  obtain ⟨v,sm,_,dim,_,_,_,a,_,_,_,amp,_,vol,h,_,rho,root,bound⟩ :=
    PanelB.smoothDegreeFiveSectionStatement_proved k _ I.subschemeι L ind I.ker_subschemeι smooth d
  exact ⟨L,ind,realizes_of_exact (I.subschemeι ≫ projToSpecCoeff k 9) 2 5 v sm dim a amp rho
    (vol.trans (by decide)) (greatest_of_power a h (r := 2) (by decide) root bound)⟩

theorem indexTwoModels_proved : IndexTwoModels k :=
  ⟨weighted_realizes k, quartic_cover_realizes k, cubic_realizes k,
    two_quadrics_realize k, plucker_realizes k⟩

end FanoThreefolds.PanelF.AllLabelsExistence
