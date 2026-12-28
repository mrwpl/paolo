import RationalCurves.RebaseFrames
import RationalCurves.PulledPairing
import MiyaokaMori.AlgebraicGeometry.Modules.Pullback.PullbackFrameIsFrame

/-! Pull back the prescribed vectors, rather than choosing an unrelated
trivialisation of the pulled bundle. -/

open AlgebraicGeometry CategoryTheory Module
open AlgebraicGeometry.Scheme.Modules MiyaokaMori.DualPullback
universe u
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {X Y : Scheme.{u}} {V : X.Modules} {A : X.Opens} {r : ℕ}
  (b : BundleFrame V A (Fin r)) (s : Y ⟶ X)

def BundleFrame.pullFrame :
    BundleFrame ((Scheme.Modules.pullback s).obj V) (s ⁻¹ᵁ A) (Fin r) :=
  (ofFrame (isFrameOn_pullback s V A
    (b.reindex Equiv.ulift.symm).frame_on)).reindex Equiv.ulift

theorem BundleFrame.pullFrame_basis {W : Y.Opens} (h : W ≤ s ⁻¹ᵁ A) (a : Fin r) :
    (b.pullFrame s).basis W h a = pullbackSectionsOn s V A W h (b.basis A le_rfl a) := by
  unfold pullFrame
  simp only [reindex, ofFrame, Basis.reindex_apply, basis_of_frame, unitFrame', Equiv.apply_symm_apply, Equiv.symm_symm]
  rfl

theorem BundleFrame.rebase_pull (b' : Basis (Fin r) Γ(X,A) Γ(V,A))
    {W : Y.Opens} (h : W ≤ s ⁻¹ᵁ A) (a : Fin r) :
    ((b.rebase b').pullFrame s).basis W h a = pullbackSectionsOn s V A W h (b' a) := by
  rw [pullFrame_basis,rebase_apply]
  simp

end
end RationalCurves
