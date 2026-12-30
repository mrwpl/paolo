import RationalCurves.SheafDeterminant

/-!
# Version 13, lines 58–77, 84–96
An independent check of the local direct sum and the global isomorphism.
No field or affine restriction on the base scheme.
-/

open Module CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped Classical TensorProduct DirectSum
universe u
namespace RationalCurves
noncomputable section
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{u}} {T : X.Modules} {U : X.Opens}
  {k r : ℕ} [NeZero k] (W : Weights k) (m : ℕ)

/-- On a frame open this is the actual direct sum from line 65. -/
def local_sum_checked (b : BundleFrame T U (Fin r)) :
    (⨁ d : {i : Fin k → ℕ // ∑ q, W.w q * i q = m},
      ⨂[Γ(X,U)] q : Fin k,
        ↥((LinearMap.range (SymmetricAlgebra.ι Γ(X,U) (Γ(T,U) →ₗ[Γ(X,U)] Γ(X,U)))) ^
          (d.val q))) ≃ₗ[Γ(X,U)] Γ(W.weightedSheaf T r m,U) :=
  W.tensorSection m ⟨b⟩

variable [NeZero r]

theorem rank_sheaf_checked
    (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty (BundleFrame T U (Fin r))) :
    ∀ x : X, ∃ V : X.Opens, x ∈ V ∧
      Nonempty (BundleFrame (W.weightedSheaf T r m) V (Fin (Fintype.card (W.Mon r m)))) :=
  W.weightedRank m h

def determinant_sheaf_checked
    (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty (BundleFrame T U (Fin r))) :
    (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
      (moduleExteriorPresheaf X
        ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
          (W.tensorPresheaf T r m)).val (Fintype.card (W.Mon r m))) ≅
    moduleTensorPower
      ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
        (moduleDualPresheaf
          ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
            (moduleExteriorPresheaf X T.val r))))
      (∑ M : W.Mon r m, ∑ q : Fin k, M.exp (q, (0 : Fin r))) :=
  W.sheafDeterminant m h

#check @local_sum_checked
#check @Weights.tensorSection_res
#check @rank_sheaf_checked
#check @determinant_sheaf_checked
#check @Weights.sheafDeterminant_on
#print axioms BundleFrame.coordinates
#print axioms BundleFrame.transitions
#print axioms LocalCoordinates.injective
#print axioms LocalCoordinates.surjective
#print axioms PreLine.chart
#print axioms LineChart.isFrame
#print axioms wedgeRes_apply
#print axioms BundleFrame.det_change
#print axioms LineChart.dual_change
#print axioms LineChart.tensor_change
#print axioms LineChart.power_change
#print axioms BundleFrame.negative_change
#print axioms Weights.sumRes_in_frame
#print axioms Weights.sumRes_comp
#print axioms Weights.weightedSheaf
#print axioms Weights.polynomialCoordinates
#print axioms Weights.tensorSection
#print axioms Weights.tensorSection_res
#print axioms Weights.weightedRank
#print axioms Weights.weighted_det_change
#print axioms Weights.localComparison_independent
#print axioms BasisComparison.iso_on
#print axioms Weights.sheafDeterminant
#print axioms Weights.sheafDeterminant_on
#print axioms local_sum_checked
#print axioms rank_sheaf_checked
#print axioms determinant_sheaf_checked

end
end RationalCurves
