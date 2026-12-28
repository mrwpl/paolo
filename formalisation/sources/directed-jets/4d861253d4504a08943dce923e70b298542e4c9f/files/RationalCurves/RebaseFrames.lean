import RationalCurves.GeometricRank
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Determinant

/-! A frame on an open can be changed by any basis change over the
ring of that open. The change remains invertible on every subopen. -/

open AlgebraicGeometry CategoryTheory Module
open AlgebraicGeometry.Scheme.Modules
universe u v
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{u}} {U A : X.Opens} {M : X.Modules} {I : Type v}
  [Fintype I] [DecidableEq I] (b : BundleFrame M U I) (c : Basis I Γ(X,U) Γ(M,U))

theorem BundleFrame.unit_change (h : A ≤ U) :
    IsUnit ((b.basis A h).det (fun i => M.res h (c i))) := by
  have e : (b.basis A h).toMatrix (fun i => M.res h (c i)) =
      (restriction (X := X) h).mapMatrix ((b.basis U le_rfl).toMatrix c) := by
    ext i j
    exact b.coordinates le_rfl h (c j) i
  rw [Basis.det_apply,e,← RingHom.map_det]
  exact ((b.basis U le_rfl).isUnit_det c).map _

def BundleFrame.rebase : BundleFrame M U I where
  basis A h :=
    let u := ((b.basis A h).is_basis_iff_det).mpr (b.unit_change c h)
    Basis.mk u.1 u.2.ge
  compat a h j := by simp [M.res_res]

theorem BundleFrame.rebase_apply (h : A ≤ U) (j : I) :
    ((b.rebase c).basis A h) j = M.res h (c j) := by simp [rebase]

end
end RationalCurves
