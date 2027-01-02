import RationalCurves.RadialSheafDeterminant
import RationalCurves.GeometricRank

/-! Expanded verification of the line extension and its weighted consequence.
The data supplied here are a genuine short exact sequence of module sheaves
and a local rank condition on its quotient. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped Classical
universe u
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 3000

variable {X : Scheme.{u}} {E V : X.Modules} {d k : ℕ}
  (i : SheafOfModules.unit X.ringCatSheaf ⟶ E) (p : E ⟶ V)
  (z : i ≫ p = 0) (h : (ShortComplex.mk i p z).ShortExact)
  (b : ∀ x : X, ∃ A : X.Opens, x ∈ A ∧ Nonempty (BundleFrame V A (Fin d)))

include h b in
theorem line_extension_checked :
    (∀ x : X, ∃ A : X.Opens, x ∈ A ∧ Nonempty (BundleFrame E A (Fin (d+1)))) ∧
    Nonempty ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
      (moduleExteriorPresheaf X E.val (d+1)) ≅
      (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
        (moduleExteriorPresheaf X V.val d)) := by
  let S : Radial.Sequence E V := ⟨i,p,z,h⟩
  exact ⟨S.rank b, ⟨S.det b⟩⟩

include h b in
theorem weighted_extension_checked [NeZero k] (W : Weights k) (m : ℕ) :
    Nonempty ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
      (moduleExteriorPresheaf X
        ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
          (W.tensorPresheaf E (d+1) m)).val (Fintype.card (W.Mon (d+1) m))) ≅
    moduleTensorPower
      ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
        (moduleDualPresheaf
          ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
            (moduleExteriorPresheaf X V.val d))))
      (∑ M : W.Mon (d+1) m, ∑ q : Fin k, M.exp (q, (0 : Fin (d+1))))) := by
  let S : Radial.Sequence E V := ⟨i,p,z,h⟩
  exact ⟨S.weighted b W m⟩

theorem rank_checked : (∀ x : X, ∃ A : X.Opens, x ∈ A ∧ Nonempty (BundleFrame V A (Fin d))) ↔
    V.IsLocallyFree ∧ V.IsFiniteType ∧ ∀ x : X, rankAtStalk V x = d := bundleRank_iff

#check @rank_checked
#check @BundleRank.pull
#print axioms BundleFrame.reindex
#print axioms BundleFrame.frame_on
#print axioms BundleFrame.trivialize
#print axioms basis_of_frame
#print axioms ofFrame
#print axioms BundleFrame.rank
#print axioms BundleRank.local_trivializations
#print axioms BundleRank.lf
#print axioms BundleRank.ft
#print axioms BundleRank.stalk
#print axioms ofStalkRank
#print axioms bundleRank_iff
#print axioms rank_checked
#print axioms BundleRank.pull
#check @line_extension_checked
#check @weighted_extension_checked
#check @Radial.Sequence.Chart.total_first
#check @Radial.Sequence.Chart.total_project
#check @Radial.Sequence.det_on
#print axioms Radial.Sequence.inc
#print axioms Radial.Sequence.proj
#print axioms Radial.Sequence.radial_res
#print axioms Radial.Sequence.injective
#print axioms Radial.Sequence.exact_sections
#print axioms Radial.Sequence.cover
#print axioms Radial.Sequence.Chart.proj_up
#print axioms Radial.Sequence.Chart.restrict
#print axioms Radial.Sequence.Chart.rows
#print axioms Radial.Sequence.Chart.total
#print axioms Radial.Sequence.Chart.total_first
#print axioms Radial.Sequence.Chart.total_project
#print axioms Radial.Sequence.Chart.total_det
#print axioms Radial.Sequence.rank
#print axioms Radial.Sequence.Chart.compare
#print axioms Radial.Sequence.Chart.compare_independent
#print axioms Radial.Sequence.detLine
#print axioms Radial.Sequence.det
#print axioms Radial.Sequence.det_on
#print axioms Radial.Sequence.Chart.comparePower
#print axioms Radial.Sequence.Chart.comparePower_independent
#print axioms Radial.Sequence.detPower
#print axioms Radial.Sequence.weighted
#print axioms line_extension_checked
#print axioms weighted_extension_checked

end
end RationalCurves
