import FanoThreefolds.NativeConnectedFamiliesTarget
import FanoThreefolds.NativeAllLabelsExistenceProof
import FanoThreefolds.NativeSpecialFamilyComparisonProof
import FanoThreefolds.NativeGenusTwelveConstructionProof

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelF.API20261208
universe u
namespace FanoThreefolds.PanelF.ConnectedFamilies
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] MvPolynomial.weightedGradedAlgebra
open FanoThreefolds.PanelF.AllLabelsExistence
open FanoThreefolds.PanelF.Claude20261208

variable {k : Type u} [Field k]

private theorem literal_embedded {n : ℕ}
    (I : (AlgebraicGeometry.Proj (polyGrading k n)).IdealSheafData)
    (sm : Smooth (I.subschemeι ≫ projToSpecCoeff k n)) :
    Embedded (⟨I.subscheme,I.subschemeι ≫ projToSpecCoeff k n⟩ : SchemeOverField k) n I :=
  ⟨I.subschemeι,inferInstance,rfl,I.ker_subschemeι,sm⟩

variable [IsAlgClosed k] [CharZero k]

/-- The numerical assertions are transported along actual finite family chains
from a concrete model with the given integral label. -/
theorem branch_of_model {Y : Scheme.{u}} {s : Y ⟶ Spec (.of k)} {r d : ℤ}
    {P : SchemeOverField k → Prop} (w : Realizes s r d) (member : P ⟨Y,s⟩)
    (pairs : ∀ X Z : SchemeOverField k, P X → P Z → DeformationEquivalent X Z) : Branch k r d P := by
  refine ⟨⟨⟨Y,s⟩,member⟩,?_,pairs⟩
  intro X hx
  obtain ⟨fano,_,_,_,_,labels⟩ :=
    deformationInvariantsStatement_proved k ⟨Y,s⟩ X w.2.1 (pairs _ X member hx)
  refine ⟨?_,fano,(labels 1 r d).mp w.2.2⟩
  obtain ⟨v,_,_,_⟩ := fano
  exact v.toIsVariety.toIsIntegral

theorem branchProjectiveModel (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] :
    Branch K 4 1 ProjectiveModel := by
  refine branch_of_model (P := ProjectiveModel) (projective_realizes K) (overIso_refl _) ?_
  intro X Z hx hz
  let P : SchemeOverField K := ⟨_,projToSpecCoeff K 3⟩
  exact (deformation_iso_compatibility X P Z P hx hz).2 ((deformation_equivalence (k := K)).refl P)

theorem branchQuadricModel
    (pairs : ∀ X Z : SchemeOverField k, QuadricModel X → QuadricModel Z → DeformationEquivalent X Z) :
    Branch k 3 2 QuadricModel := by
  obtain ⟨Q,nz,w⟩ := quadric_realizes k
  refine branch_of_model w ?_ pairs
  obtain ⟨_,sm,_,_⟩ := w.2.1
  exact ⟨Q,nz,literal_embedded _ sm⟩

theorem branchDegreeOne
    (pairs : ∀ X Z : SchemeOverField k, DegreeOne X → DegreeOne Z → DeformationEquivalent X Z) :
    Branch k 2 1 DegreeOne := by
  obtain ⟨F,adm,w⟩ := weighted_realizes k
  refine branch_of_model w ?_ pairs
  exact ⟨F,adm,overIso_refl _⟩

theorem branchDegreeTwo
    (pairs : ∀ X Z : SchemeOverField k, DegreeTwo X → DegreeTwo Z → DeformationEquivalent X Z) :
    Branch k 2 2 DegreeTwo := by
  obtain ⟨F,nz,br,w⟩ := quartic_cover_realizes k
  refine branch_of_model w ?_ pairs
  exact ⟨F,nz,br,overIso_refl _⟩

theorem branchDegreeThree
    (pairs : ∀ X Z : SchemeOverField k, DegreeThree X → DegreeThree Z → DeformationEquivalent X Z) :
    Branch k 2 3 DegreeThree := by
  obtain ⟨F,nz,w⟩ := cubic_realizes k
  refine branch_of_model w ?_ pairs
  obtain ⟨_,sm,_,_⟩ := w.2.1
  exact ⟨F,nz,literal_embedded _ sm⟩

theorem branchDegreeFour
    (pairs : ∀ X Z : SchemeOverField k, DegreeFour X → DegreeFour Z → DeformationEquivalent X Z) :
    Branch k 2 4 DegreeFour := by
  obtain ⟨Q,R,reg,w⟩ := two_quadrics_realize k
  refine branch_of_model w ?_ pairs
  obtain ⟨_,sm,_,_⟩ := w.2.1
  exact ⟨Q,R,reg,literal_embedded _ sm⟩

theorem branchDegreeFive
    (pairs : ∀ X Z : SchemeOverField k, DegreeFive X → DegreeFive Z → DeformationEquivalent X Z) :
    Branch k 2 5 DegreeFive := by
  obtain ⟨L,ind,w⟩ := plucker_realizes k
  refine branch_of_model w ?_ pairs
  obtain ⟨_,sm,dim,_⟩ := w.2.1
  exact ⟨L,ind,literal_embedded _ sm,dim⟩

theorem branchGenusTwo
    (pairs : ∀ X Z : SchemeOverField k, GenusTwo X → GenusTwo Z → DeformationEquivalent X Z) :
    Branch k 1 2 GenusTwo := by
  obtain ⟨F,nz,br,w⟩ := genusTwo_realizes k
  refine branch_of_model w ?_ pairs
  exact ⟨F,nz,br,overIso_refl _⟩

theorem branchGenusFour
    (pairs : ∀ X Z : SchemeOverField k, GenusFour X → GenusFour Z → DeformationEquivalent X Z) :
    Branch k 1 6 GenusFour := by
  obtain ⟨Q,F,reg,w⟩ := genusFour_realizes k
  refine branch_of_model w ?_ pairs
  obtain ⟨_,sm,_,_⟩ := w.2.1
  exact ⟨Q,F,reg,literal_embedded _ sm⟩

theorem branchGenusFive
    (pairs : ∀ X Z : SchemeOverField k, GenusFive X → GenusFive Z → DeformationEquivalent X Z) :
    Branch k 1 8 GenusFive := by
  obtain ⟨Q,R,T,reg,w⟩ := genusFive_realizes k
  refine branch_of_model w ?_ pairs
  obtain ⟨_,sm,_,_⟩ := w.2.1
  exact ⟨Q,R,T,reg,literal_embedded _ sm⟩

theorem branchGenusSeven
    (pairs : ∀ X Z : SchemeOverField k, GenusSeven X → GenusSeven Z → DeformationEquivalent X Z) :
    Branch k 1 12 GenusSeven := by
  obtain ⟨L,ind,w⟩ := genusSeven_realizes k
  refine branch_of_model w ?_ pairs
  obtain ⟨_,sm,dim,_⟩ := w.2.1
  exact ⟨L,ind,literal_embedded _ sm,dim⟩

theorem branchGenusEight
    (pairs : ∀ X Z : SchemeOverField k, GenusEight X → GenusEight Z → DeformationEquivalent X Z) :
    Branch k 1 14 GenusEight := by
  obtain ⟨L,ind,w⟩ := genusEight_realizes k
  refine branch_of_model w ?_ pairs
  obtain ⟨_,sm,dim,_⟩ := w.2.1
  exact ⟨L,ind,literal_embedded _ sm,dim⟩

theorem branchGenusNine
    (pairs : ∀ X Z : SchemeOverField k, GenusNine X → GenusNine Z → DeformationEquivalent X Z) :
    Branch k 1 16 GenusNine := by
  obtain ⟨L,ind,w⟩ := genusNine_realizes k
  refine branch_of_model w ?_ pairs
  obtain ⟨_,sm,dim,_⟩ := w.2.1
  exact ⟨L,ind,literal_embedded _ sm,dim⟩

theorem branchGenusTen
    (pairs : ∀ X Z : SchemeOverField k, GenusTen X → GenusTen Z → DeformationEquivalent X Z) :
    Branch k 1 18 GenusTen := by
  obtain ⟨L,ind,w⟩ := genusTen_realizes k
  refine branch_of_model w ?_ pairs
  obtain ⟨_,sm,dim,_⟩ := w.2.1
  exact ⟨L,ind,literal_embedded _ sm,dim⟩

theorem branchGenusThree (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] :
    Branch K 1 4 GenusThree := by
  obtain ⟨F,nz,w⟩ := genusThree_realizes K
  refine branch_of_model (P := GenusThree) w ?_
    (SpecialFamilyComparison.specialFamilyComparisonStatement_proved K).1
  obtain ⟨_,sm,_,_⟩ := w.2.1
  let I := quarticAuxiliaryIdeal F
  exact Or.inl ⟨⟨I.subschemeι,F,inferInstance,nz,I.ker_subschemeι,rfl⟩,sm⟩

theorem branchGenusSix (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] :
    Branch K 1 10 GenusSix := by
  obtain ⟨L,Q,ind,w⟩ := genusSix_realizes K
  refine branch_of_model (P := GenusSix) w ?_
    (SpecialFamilyComparison.specialFamilyComparisonStatement_proved K).2
  obtain ⟨_,sm,dim,_⟩ := w.2.1
  let I := PanelE.GenusSix.sectionIdeal L Q
  exact ⟨I.subschemeι,L,Q,inferInstance,ind,rfl,I.ker_subschemeι,sm,dim⟩

open FanoThreefolds.PanelE.GenusTwelve in
private theorem genusTwelve_link (X : SchemeOverField k) (hx : GenusTwelve X) :
    DeformationEquivalent (Reference.object k) X := by
  obtain ⟨B,_,⟨j,closed,base,ker,sm⟩,dim⟩ := hx
  letI : IsClosedImmersion j := closed
  letI : Smooth (j ≫ projToSpecCoeff k orderedDimension) := (congrArg Smooth base).mpr sm
  obtain ⟨p,q,hp,hq⟩ := Family.endpoints B j ker dim.le
  have link := deformation_family_membership _ _ (Family.link B j hp hq ker)
  have same : embeddedObject j = X := by
    change (⟨X.obj,j ≫ projToSpecCoeff k orderedDimension⟩ : SchemeOverField k) = X
    rw [base]
  exact (congrArg (DeformationEquivalent (Reference.object k)) same).mp link

theorem branchGenusTwelve (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] :
    Branch K 1 22 GenusTwelve := by
  obtain ⟨B,adm,w⟩ := genusTwelve_realizes K
  refine branch_of_model w ?_ ?_
  · obtain ⟨_,sm,dim,_⟩ := w.2.1
    exact ⟨B,adm,literal_embedded _ sm,dim⟩
  · intro X Z hx hz
    have rel := deformation_equivalence (k := K)
    exact rel.trans (rel.symm (genusTwelve_link X hx)) (genusTwelve_link Z hz)

end FanoThreefolds.PanelF.ConnectedFamilies
