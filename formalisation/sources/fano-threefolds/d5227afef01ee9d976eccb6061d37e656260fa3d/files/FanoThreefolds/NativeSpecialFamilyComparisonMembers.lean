import FanoThreefolds.NativeSpecialFamilyComparisonModel
import FanoThreefolds.NativeSpecialFamilyComparisonPlane
import FanoThreefolds.NativeGenusSixConstructionProof
import FanoThreefolds.NativeGenusSixExistenceDirectionCover
import FanoThreefolds.NativeGenusSixConstructionVertexValue
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportSpecialization

open AlgebraicGeometry CategoryTheory Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelF.API20261208
open FanoThreefolds.PanelE.GenusSix FanoThreefolds.PanelE.GenusSix.Existence
open FanoThreefolds.PanelG.RegularCut (equationIdeal)

universe u
namespace FanoThreefolds.PanelF.SpecialFamilyComparison.GM
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

/-- Both types of section use three linear forms and one ambient quadric. -/
structure Forms (R : Type u) [CommRing R] where
  L : Fin 3 → polyGrading R 10 1
  F : polyGrading R 10 2

variable {k : Type u} [Field k]

abbrev ideal (A : Forms k) := sectionIdeal A.L (restrictQuadric A.L A.F)
abbrev inclusion (A : Forms k) := (ideal A).subschemeι
abbrev projection (A : Forms k) := inclusion A ≫ projToSpecCoeff k 10
abbrev member (A : Forms k) : SchemeOverField k := ⟨(ideal A).subscheme,projection A⟩

def Admissible (A : Forms k) : Prop :=
  LinearIndependent k A.L ∧ Smooth (projection A) ∧ topologicalKrullDim (ideal A).subscheme = 3

theorem of_supplied (X : SchemeOverField k) (hx : SuppliedSix X) :
    ∃ A : Forms k, Admissible A ∧ OverIso X (member A) := by
  obtain ⟨j,L,Q,closed,ind,base,ker,sm,dim⟩ := hx
  letI : IsClosedImmersion j := closed
  letI : Smooth X.map := sm
  obtain ⟨F,h⟩ := lift_section L ind Q
  let A : Forms k := ⟨L,F⟩
  obtain ⟨e,_,eqn,_⟩ := suppliedIdentification_of_kernel X.map j L (restrictQuadric L F)
    base (ker.trans h)
  have tri : e.inv ≫ X.map = projection A := e.inv_comp_eq.mpr eqn.symm
  have smooth : Smooth (projection A) := (congrArg Smooth tri).mp
    (inferInstanceAs (Smooth (e.inv ≫ X.map)))
  have size : topologicalKrullDim (ideal A).subscheme = 3 :=
    (IsHomeomorph.topologicalKrullDim_eq _ (Scheme.homeoOfIso e).isHomeomorph).symm.trans dim
  exact ⟨A,⟨ind,smooth,size⟩,⟨e,eqn⟩⟩

private theorem support_at_vertex {d : ℕ} (P : polyGrading k 10 d)
    (h : P.val.coeff (Finsupp.single 0 d) = 0) : Vertex.point k ∈ (equationIdeal P).support := by
  have inc : Ideal.span ((MvPolynomial.X : Fin 11 → MvPolynomial (Fin 11) k) ''
      Set.range (Fin.succ : Fin 10 → Fin 11)) ≤ (Vertex.point k).asHomogeneousIdeal.toIdeal := by
    apply Ideal.span_le.mpr
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    exact Coordinates.vertex_direction_mem i
  exact (mem_equation_support_iff P _).mpr
    (inc (Coordinates.mem_direction_ideal_of_pure_coefficient_zero P.val P.property h))

/-- The relative quadric may supply the nonzero coefficient at the vertex
even when all three rows vanish there. -/
theorem directions (A : Forms k) (good : Admissible A) :
    (⨆ b : Fin 10, subschemeChart (inclusion A) b.succ) = ⊤ := by
  letI : Smooth (projection A) := good.2.1
  have outside := vertex_not_in_range (projection A) (inclusion A) A.L (restrictQuadric A.L A.F)
    (ideal A).ker_subschemeι good.2.2.le
  apply (directionCover A.L A.F ?_).1
  by_contra! all
  have plane : Vertex.point k ∈ (linearIdeal A.L).support := by
    unfold linearIdeal
    rw [Scheme.IdealSheafData.support_iSup]
    exact TopologicalSpace.Closeds.mem_iInf.mpr (fun i => support_at_vertex (A.L i) (all.1 i))
  have mem : Vertex.point k ∈ (ideal A).support := by
    rw [ideal,sectionIdeal_eq_ambient,Scheme.IdealSheafData.support_sup,
      Scheme.IdealSheafData.support_sup]
    exact ⟨vertex_mem_cone k,plane,support_at_vertex A.F all.2⟩
  apply outside
  change Vertex.point k ∈ Set.range (ideal A).subschemeι
  rw [(ideal A).range_subschemeι]
  exact mem

theorem fano [IsAlgClosed k] [CharZero k] (A : Forms k) (ind : LinearIndependent k A.L)
    (sm : SmoothOfRelativeDimension 3 (projection A)) : FanoMember (member A) := by
  letI : Nonempty (ideal A).subscheme := section_nonempty A.L A.F
  letI : SmoothOfRelativeDimension 3 (projection A) := sm
  have dim : topologicalKrullDim (ideal A).subscheme = 3 := by
    simpa using topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field 3 (projection A)
  have result := genusSixConstructionStatement_proved k (ideal A).subscheme (projection A)
    (inclusion A) A.L (restrictQuadric A.L A.F) ind rfl (ideal A).ker_subschemeι
    (SmoothOfRelativeDimension.smooth 3 (projection A)) dim
  obtain ⟨v,s,_,d,_,_,_,_,_,_,_,ample,_⟩ := result.2
  exact ⟨v,s,d,ample⟩

end
end FanoThreefolds.PanelF.SpecialFamilyComparison.GM
