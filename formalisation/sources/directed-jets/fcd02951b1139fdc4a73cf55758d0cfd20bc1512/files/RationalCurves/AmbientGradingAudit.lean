import RationalCurves.AmbientBaseChange

/-! Check both the actual graded sheaf and its local coefficient
substitution, without a flatness condition on the map of schemes. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MiyaokaMori.DualPullback
universe u
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3500

variable {X C : Scheme.{u}} (L : X.Modules) [L.IsLineBundle] (k : ℕ) [NeZero k]
  (r : ℕ) [NeZero r] (m : ℕ) (f : C ⟶ X)

theorem ambient_component_pullback :
    Nonempty ((Scheme.Modules.pullback f).obj ((Weights.jet k).weightedSheaf (copies L r) r m) ≅
      (Scheme.weightedSymAlgebra (Ambient.blocks ((Scheme.Modules.pullback f).obj L) k r)).part m) :=
  ⟨Ambient.identify L k r m f⟩

theorem ambient_coefficients {U W : X.Opens} {A : C.Opens} {x : Γ(L,U)}
    (h : IsFrame L U x) (a : A ≤ f ⁻¹ᵁ U) (ha : IsAffineOpen A)
    (e : W ≤ U) (b : A ≤ f ⁻¹ᵁ W)
    (s : Γ((Weights.jet k).weightedSheaf (copies L r) r m,W)) :
    Ambient.localPoly k r (Ambient.transfer h f) a ha
      ((Ambient.algebra ((Scheme.Modules.pullback f).obj L) k r).ofPiece A m
        ((Ambient.identify L k r m f).hom.app A
          (pullbackSectionsOn f (Ambient.tensors L k r m) W A b s))) =
        MvPolynomial.map (f.appLE W A b).hom
          (((Weights.jet k).chart m (Copies.frame r h) e s).val) := by
  rw [Ambient.identify_coordinates k r m h f a ha,Ambient.scalar_extension k r m h f a e b]
  rfl

#check @ambient_component_pullback
#check @ambient_coefficients
#check @Cone.Data.kernel_cut
#print axioms ambient_component_pullback
#print axioms ambient_coefficients
#print axioms BasisIso.symm
#print axioms BasisIso.pieces
#print axioms BasisIso.covers
#print axioms BasisIso.extOn
#print axioms BasisIso.exists_image
#print axioms BasisIso.value
#print axioms BasisIso.value_res
#print axioms BasisIso.lin
#print axioms BasisIso.natural
#print axioms BasisIso.hom
#print axioms BasisIso.symm_comp
#print axioms BasisIso.iso
#print axioms BasisIso.iso_on
#print axioms Ambient.coefficients
#print axioms Ambient.coefficients_bijective
#print axioms Ambient.pieceChart
#print axioms Ambient.piece_res
#print axioms Ambient.piece_change
#print axioms Ambient.tensors
#print axioms Ambient.pieceIso
#print axioms Ambient.pieceIso_formula
#print axioms Ambient.pieceIso_independent
#print axioms Ambient.pieceIso_natural
#print axioms Ambient.tensorBasis
#print axioms Ambient.tensorIso
#print axioms Ambient.tensorIso_app
#print axioms Ambient.tensorIso_coordinates
#print axioms Cone.Data.toDirected
#print axioms Cone.Data.toDirected_epi
#print axioms Cone.Data.kernel_cut
#print axioms Ambient.basisT
#print axioms Ambient.pulled
#print axioms Ambient.chart_on_basis
#print axioms Ambient.pulledChart
#print axioms Ambient.pulledChart_basis
#print axioms Ambient.pulled_base
#print axioms Ambient.scalar_extension
#print axioms Ambient.pulled_res
#print axioms Ambient.chart_scale
#print axioms Ambient.pulled_change
#print axioms Ambient.transfer
#print axioms Ambient.localBase
#print axioms Ambient.localBase_coordinates
#print axioms Ambient.localBase_change
#print axioms Ambient.localBase_res
#print axioms Ambient.pullBasis
#print axioms Ambient.pullTensors
#print axioms Ambient.identify
#print axioms Ambient.pullTensors_app
#print axioms Ambient.identify_coordinates

end
end RationalCurves
