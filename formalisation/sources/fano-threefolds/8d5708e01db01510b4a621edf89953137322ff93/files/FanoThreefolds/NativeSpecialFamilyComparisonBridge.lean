import FanoThreefolds.NativeSpecialFamilyComparisonModel
import FanoThreefolds.APIDeformationRelationUnit03
import FanoThreefolds.PanelEConstructionProof

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
open FanoThreefolds.PanelE.API20261208 FanoThreefolds.PanelF.API20261208

universe u
namespace FanoThreefolds.PanelF.SpecialFamilyComparison
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

/-- Use the actual cover algebra and branch data to enter the genus-three family. -/
theorem toQuartic (X : SchemeOverField k) (model : SuppliedThree X) :
    ∃ W : SchemeOverField k, QuarticMember W.map ∧ Smooth W.map ∧ DeformationEquivalent X W := by
  rcases model with ⟨quartic,sm⟩ | ⟨Y,j,q,b,π,closed,nq,ker,sm,nb,sb,finite,flat,alg,tri⟩
  · exact ⟨X,quartic,sm,deformation_equivalence.refl X⟩
  letI : IsClosedImmersion j := closed
  letI : IsFinite π := finite
  letI : Flat π := flat
  have all := PanelE.smoothDoubleQuadricStatement_proved k Y j q nq ker sm b nb sb X.obj π alg
  obtain ⟨v,smooth,_,d,_,_,_,_,_,_,_,ample,_,cube,_,_,rho,idx⟩ := all
  have member : GenusThreeMember (π ≫ j ≫ projToSpecCoeff k 4) := ⟨v,smooth,d,ample,rho,idx,cube⟩
  rw [tri] at member
  obtain ⟨proj,s,dim,volume⟩ := member
  letI : IsProjectiveVariety k X.map := proj
  letI : Smooth X.map := s
  obtain ⟨W,f,h,deform⟩ := deformation_genus_three X.obj X.map dim volume
  obtain ⟨_,sw,_⟩ := h
  exact ⟨W,f,sw,deform⟩

end FanoThreefolds.PanelF.SpecialFamilyComparison
