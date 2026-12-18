import FanoThreefolds.NativeAllLabelsExistenceAdapters
import FanoThreefolds.PanelEGenusTwoSexticExistence
import FanoThreefolds.PanelEQuartic
import FanoThreefolds.PanelEGenusFourFamily
import FanoThreefolds.PanelEGenusFiveFamily
import FanoThreefolds.NativeGenusSixExistenceProof

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
universe u
namespace FanoThreefolds.PanelF.AllLabelsExistence
attribute [local instance] MvPolynomial.gradedAlgebra

variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]

theorem genusTwo_realizes :
    ∃ F : polyGrading k 3 6, F.val ≠ 0 ∧ PanelE.IsSmoothSexticBranch F ∧
      Realizes (PanelE.sexticDoubleProjection F ≫ projToSpecCoeff k 3) 1 2 := by
  let F := PanelE.SexticParameters.fermat k
  obtain ⟨U,inside,fibres⟩ := (PanelE.genusTwoExistenceStatement_proved.{u}).2 k
  obtain ⟨nz,smooth⟩ := (fibres k F).1.mp inside
  obtain ⟨v,sm,_,dim,_,_,_,a,_,_,_,amp,_,vol,_,_,rho,idx⟩ := (fibres k F).2 inside
  exact ⟨F,nz,smooth,realizes_of_exact (PanelE.sexticDoubleProjection F ≫ projToSpecCoeff k 3)
    1 2 v sm dim a amp rho (vol.trans (by decide)) idx⟩

theorem genusThree_realizes :
    ∃ F : polyGrading k 4 4, F.val ≠ 0 ∧
      Realizes ((quarticAuxiliaryIdeal F).subschemeι ≫ projToSpecCoeff k 4) 1 4 := by
  obtain ⟨F,_,nz,_,smooth⟩ := PanelE.smoothQuarticThreefoldExistenceStatement_proved k
  let I := quarticAuxiliaryIdeal F
  obtain ⟨v,sm,_,dim,_,_,_,a,_,_,_,amp,_,vol,_,_,rho,idx⟩ :=
    PanelE.smoothQuarticThreefoldStatement_proved k _ I.subschemeι F nz I.ker_subschemeι smooth
  exact ⟨F,nz,realizes_of_exact (I.subschemeι ≫ projToSpecCoeff k 4) 1 4 v sm dim a amp rho
    (vol.trans (by decide)) idx⟩

theorem genusFour_realizes :
    ∃ (q : polyGrading k 5 2) (c : polyGrading k 5 3), PanelE.GenusFour.RegularPair q c ∧
      Realizes ((PanelE.GenusFour.pairIdeal q c).subschemeι ≫ projToSpecCoeff k 5) 1 6 := by
  obtain ⟨U,⟨q,c,_,_,inside⟩,_,_,fibres⟩ :=
    (PanelE.GenusFour.Family.locusStatement_proved.{u}).2.2 k
  obtain ⟨reg,_,_,model⟩ := (fibres k q c).2 inside
  obtain ⟨v,sm,_,dim,_,_,_,a,_,_,_,amp,_,vol,_,_,_,_,_,rho,idx⟩ :=
    @model (inferInstance : IsAlgClosed k)
  let j := (PanelE.GenusFour.pairIdeal q c).subschemeι
  exact ⟨q,c,reg,realizes_of_exact (j ≫ projToSpecCoeff k 5) 1 6 v sm dim a amp rho
    (vol.trans (by decide)) idx⟩

theorem genusFive_realizes :
    ∃ q r t : polyGrading k 6 2, PanelE.GenusFive.RegularTriple q r t ∧
      Realizes ((PanelE.GenusFive.tripleIdeal q r t).subschemeι ≫ projToSpecCoeff k 6) 1 8 := by
  obtain ⟨U,⟨q,r,t,_,inside⟩,_,_,fibres⟩ :=
    (PanelE.GenusFive.Family.locusStatement_proved.{u}).2.2 k
  obtain ⟨reg,_,_,model⟩ := (fibres k q r t).2 inside
  obtain ⟨v,sm,_,dim,_,_,_,a,_,_,_,amp,_,vol,_,_,_,_,_,rho,idx⟩ :=
    @model (inferInstance : IsAlgClosed k)
  let j := (PanelE.GenusFive.tripleIdeal q r t).subschemeι
  exact ⟨q,r,t,reg,realizes_of_exact (j ≫ projToSpecCoeff k 6) 1 8 v sm dim a amp rho
    (vol.trans (by decide)) idx⟩

/-- The ordinary locus gives a witness with the restricted quadratic section.
The family certificate separately retains the special locus. -/
theorem genusSix_realizes :
    ∃ (L : Fin 3 → polyGrading k 10 1) (Q : PanelE.GenusSix.QuadraticSection L),
      LinearIndependent k L ∧
      Realizes ((PanelE.GenusSix.sectionIdeal L Q).subschemeι ≫ projToSpecCoeff k 10) 1 10 := by
  obtain ⟨U,V,⟨c,inside⟩,_,fibres⟩ :=
    (PanelE.GenusSix.Existence.genusSixExistenceStatement_proved.{u}).2.2 k
  let L := PanelE.GenusSix.Existence.rows c id
  let Q := PanelE.GenusSix.restrictQuadric L (PanelE.GenusSix.Existence.quadric c)
  obtain ⟨ind,_,_,_,_,_,model⟩ := ((fibres k).1 c inside).2.2
  obtain ⟨v,sm,_,dim,_,_,_,a,_,_,_,amp,_,vol,_,_,_,rho,idx⟩ := model
  let j := (PanelE.GenusSix.sectionIdeal L Q).subschemeι
  exact ⟨L,Q,ind,realizes_of_exact (j ≫ projToSpecCoeff k 10) 1 10 v sm dim a amp rho
    (vol.trans (by decide)) idx⟩

theorem generaTwoToSix_proved : GeneraTwoToSix k :=
  ⟨genusTwo_realizes k, genusThree_realizes k, genusFour_realizes k,
    genusFive_realizes k, genusSix_realizes k⟩

end FanoThreefolds.PanelF.AllLabelsExistence
