import FanoThreefolds.NativeAllLabelsExistenceAdapters
import FanoThreefolds.NativeGenusSevenExistenceProof
import FanoThreefolds.ClaudeGenusEightExistenceProof
import FanoThreefolds.NativeGenusNineExistenceProof
import FanoThreefolds.NativeGenusTenExistenceProof
import FanoThreefolds.NativeGenusTwelveExistenceProof

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
universe u
namespace FanoThreefolds.PanelF.AllLabelsExistence
attribute [local instance] MvPolynomial.gradedAlgebra

variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]

theorem genusSeven_realizes :
    ∃ L : Fin 7 → polyGrading k 15 1, LinearIndependent k L ∧
      Realizes ((PanelE.GenusSeven.sectionIdeal L).subschemeι ≫ projToSpecCoeff k 15) 1 12 := by
  obtain ⟨U,⟨L,inside⟩,fibres⟩ :=
    (PanelE.GenusSeven.Existence.genusSevenExistenceStatement_proved.{u}).2 k
  obtain ⟨ind,_,_,_,model⟩ := fibres k L inside
  obtain ⟨v,sm,_,dim,_,_,_,a,_,_,_,amp,_,vol,_,_,_,rho,idx⟩ := model
  let j := (PanelE.GenusSeven.sectionIdeal L).subschemeι
  exact ⟨L,ind,realizes_of_exact (j ≫ projToSpecCoeff k 15) 1 12 v sm dim a amp rho
    (vol.trans (by decide)) idx⟩

theorem genusEight_realizes :
    ∃ L : Fin 5 → polyGrading k 14 1, LinearIndependent k L ∧
      Realizes ((PanelE.API20261208.GenusEight.sectionIdeal k L).subschemeι ≫
        projToSpecCoeff k 14) 1 14 := by
  obtain ⟨U,⟨L,inside⟩,fibres⟩ :=
    (PanelE.Claude20261209.GenusEight.genusEightExistenceStatement_proved.{u}).2 k
  obtain ⟨ind,_,_,_,model⟩ := fibres k L inside
  obtain ⟨v,sm,_,dim,_,_,_,a,_,_,_,amp,_,vol,_,_,_,rho,idx⟩ := model
  let j := (PanelE.API20261208.GenusEight.sectionIdeal k L).subschemeι
  exact ⟨L,ind,realizes_of_exact (j ≫ projToSpecCoeff k 14) 1 14 v sm dim a amp rho
    (vol.trans (by decide)) idx⟩

theorem genusNine_realizes :
    ∃ L : Fin 3 → polyGrading k 13 1, LinearIndependent k L ∧
      Realizes ((PanelE.GenusNine.sectionIdeal k L).subschemeι ≫ projToSpecCoeff k 13) 1 16 := by
  obtain ⟨U,⟨L,inside⟩,fibres⟩ :=
    (PanelE.GenusNine.Existence.genusNineExistenceStatement_proved.{u}).2 k
  obtain ⟨ind,_,_,_,model⟩ := fibres k L inside
  obtain ⟨v,sm,_,dim,_,_,_,a,_,_,_,amp,_,vol,_,_,_,rho,idx⟩ := model
  let j := (PanelE.GenusNine.sectionIdeal k L).subschemeι
  exact ⟨L,ind,realizes_of_exact (j ≫ projToSpecCoeff k 13) 1 16 v sm dim a amp rho
    (vol.trans (by decide)) idx⟩

theorem genusTen_realizes :
    ∃ L : Fin 2 → polyGrading k 13 1, LinearIndependent k L ∧
      Realizes ((PanelE.GenusTen.sectionIdeal L).subschemeι ≫ projToSpecCoeff k 13) 1 18 := by
  obtain ⟨U,⟨c,inside⟩,fibres⟩ :=
    (PanelE.GenusTen.Existence.genusTenExistenceStatement_proved.{u}).2 k
  let L := PanelE.GenusTen.Existence.rows c
  obtain ⟨ind,_,_,_,_,model⟩ := fibres k c inside
  obtain ⟨v,sm,_,dim,_,_,_,a,_,_,_,amp,_,vol,_,_,_,rho,idx⟩ := model
  let j := (PanelE.GenusTen.sectionIdeal L).subschemeι
  exact ⟨L,ind,realizes_of_exact (j ≫ projToSpecCoeff k 13) 1 18 v sm dim a amp rho
    (vol.trans (by decide)) idx⟩

theorem genusTwelve_realizes :
    ∃ B : PanelE.GenusTwelve.Net k, PanelE.GenusTwelve.Admissible B ∧
      Realizes ((PanelE.GenusTwelve.sectionIdeal B).subschemeι ≫
        projToSpecCoeff k PanelE.GenusTwelve.orderedDimension) 1 22 := by
  obtain ⟨U,⟨c,inside⟩,fibres⟩ :=
    (PanelE.GenusTwelve.Existence.genusTwelveExistenceStatement_proved.{u}).2 k
  let B := PanelE.GenusTwelve.Existence.netOf c
  obtain ⟨hadm,_,_,_,_,model⟩ := fibres k c inside
  obtain ⟨v,sm,_,dim,_,_,_,a,_,_,_,amp,_,vol,_,_,_,rho,idx⟩ := model
  let j := (PanelE.GenusTwelve.sectionIdeal B).subschemeι
  exact ⟨B,hadm,realizes_of_exact (j ≫ projToSpecCoeff k PanelE.GenusTwelve.orderedDimension)
    1 22 v sm dim a amp rho (vol.trans (by decide)) idx⟩

theorem generaSevenToTwelve_proved : GeneraSevenToTwelve k :=
  ⟨genusSeven_realizes k, genusEight_realizes k, genusNine_realizes k,
    genusTen_realizes k, genusTwelve_realizes k⟩

end FanoThreefolds.PanelF.AllLabelsExistence
