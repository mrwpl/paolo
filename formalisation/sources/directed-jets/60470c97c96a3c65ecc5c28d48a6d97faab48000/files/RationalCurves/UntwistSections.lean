import RationalCurves.SheafDeterminant

/-! Calculate the sections of the tensor product of a bundle and a
line bundle on a common frame open, compatibly on every subopen. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules Module Opposite
open scoped TensorProduct
universe u
namespace RationalCurves.Twist
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 2900

variable {X : Scheme.{u}} {M L : X.Modules} {U A B V : X.Opens} {r : ℕ}
  (b : BundleFrame M U (Fin r)) (l : LineChart L U)

def raw (M : X.Modules) (a : A ≤ U) :
    (Γ(M,A) ⊗[Γ(X,A)] Γ(L,A)) ≃ₗ[Γ(X,A)] Γ(M,A) :=
  (TensorProduct.congr (LinearEquiv.refl _ _) (l.coord _ a)).trans (TensorProduct.rid _ _)

theorem raw_pure (a : A ≤ U) (v : Γ(M,A)) (x : Γ(L,A)) :
    raw l M a (v ⊗ₜ[Γ(X,A)] x) = l.coord _ a x • v := by
  rw [raw,LinearEquiv.trans_apply,TensorProduct.congr_tmul,
    LinearEquiv.refl_apply,TensorProduct.rid_tmul]

theorem raw_res (a : A ≤ U) (h : B ≤ A) (p : Γ(M,A) ⊗[Γ(X,A)] Γ(L,A)) :
    raw l M (h.trans a) ((moduleTensorPresheaf M L).map (homOfLE h).op p) =
      sectionRes M h (raw l M a p) := by
  induction p using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | tmul v x =>
    change raw l M (h.trans a) (M.res h v ⊗ₜ[Γ(X,B)] L.res h x) = _
    rw [raw_pure,raw_pure,l.compat a h,map_smulₛₗ]
    rfl

def localTensor : LocalCoordinates (moduleTensorPresheaf M L) U (Fin r) where
  coord _ a := (raw l M a).trans (b.basis _ a).equivFun
  compat a h p i := by
    change (b.basis _ (h.trans a)).repr
      (raw l M (h.trans a) ((moduleTensorPresheaf M L).map (homOfLE h).op p)) i = _
    rw [raw_res]
    exact b.coordinates a h (raw l M a p) i

def remove (a : A ≤ U) : Γ(moduleTensor M L,A) ≃ₗ[Γ(X,A)] Γ(M,A) :=
  ((localTensor b l).unitEquiv a).symm.trans (raw l M a)

theorem remove_pure (a : A ≤ U) (v : Γ(M,A)) (x : Γ(L,A)) :
    remove b l a (moduleTensorSection v x) = l.coord _ a x • v := by
  change remove b l a ((localTensor b l).unitEquiv a (v ⊗ₜ[Γ(X,A)] x)) = _
  exact (congrArg (fun y => raw l M a y)
    (((localTensor b l).unitEquiv a).symm_apply_apply (v ⊗ₜ[Γ(X,A)] x))).trans
      (raw_pure l a v x)

end
end RationalCurves.Twist
