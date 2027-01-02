import RationalCurves.DualSheafFrames
import MiyaokaMori.AlgebraicGeometry.Modules.Tensor.ModuleTensorPowers

/-! Multiplication of line coordinates on actual tensor products and powers. -/

open AlgebraicGeometry CategoryTheory Opposite AlgebraicGeometry.Scheme.Modules
open scoped TensorProduct
universe u
namespace RationalCurves.LineChart
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{u}} {A B U V : X.Opens} {L N : X.Modules}
  (l : LineChart L U) (n : LineChart N U)

def mulCoord (a : A ≤ U) : (Γ(L,A) ⊗[Γ(X,A)] Γ(N,A)) ≃ₗ[Γ(X,A)] Γ(X,A) :=
  (TensorProduct.congr (l.coord _ a) (n.coord _ a)).trans (TensorProduct.lid _ _)

theorem mulCoord_pure (a : A ≤ U) (s : Γ(L,A)) (t : Γ(N,A)) :
    mulCoord l n a (s ⊗ₜ[Γ(X,A)] t) = l.coord _ a s * n.coord _ a t := by
  rw [mulCoord, LinearEquiv.trans_apply, TensorProduct.congr_tmul, TensorProduct.lid_tmul,
    smul_eq_mul]

theorem mulCoord_res (a : A ≤ U) (h : B ≤ A) (x : Γ(L,A) ⊗[Γ(X,A)] Γ(N,A)) :
    mulCoord l n (h.trans a) ((moduleTensorPresheaf L N).map (homOfLE h).op x) =
      restriction (X := X) h (mulCoord l n a x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]
  | tmul u v =>
    change mulCoord l n (h.trans a) (L.res h u ⊗ₜ[Γ(X,B)] N.res h v) = _
    rw [mulCoord_pure, mulCoord_pure, l.compat a h, n.compat a h, map_mul]

def tensorPre : PreLine (moduleTensorPresheaf L N) U where
  coord _ a := mulCoord l n a
  compat a h x := mulCoord_res l n a h x

def tensor : LineChart (moduleTensor L N) U := (l.tensorPre n).chart

theorem tensor_pure (a : A ≤ U) (s : Γ(L,A)) (t : Γ(N,A)) :
    (l.tensor n).coord _ a (moduleTensorSection s t) = l.coord A a s * n.coord A a t :=
  ((l.tensorPre n).chart_unit a _).trans (mulCoord_pure l n a s t)

theorem tensor_change (l' : LineChart L V) (n' : LineChart N V) (a : A ≤ U) (d : A ≤ V)
    (z w : Γ(X,A)) (hl : ∀ s, l'.coord _ d s = z * l.coord _ a s)
    (hn : ∀ s, n'.coord _ d s = w * n.coord _ a s) (p : Γ(moduleTensor L N,A)) :
    (l'.tensor n').coord _ d p = (z*w) * (l.tensor n).coord _ a p := by
  refine PreLine.transition (l.tensorPre n) (l'.tensorPre n') a d (z*w) ?_ p
  change ∀ x : Γ(L,A) ⊗[Γ(X,A)] Γ(N,A), mulCoord l' n' d x = (z*w) * mulCoord l n a x
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => rw [map_add, map_add, mul_add, hu, hv]
  | tmul u v =>
    rw [mulCoord_pure, mulCoord_pure, hl, hn]
    exact mul_mul_mul_comm _ _ _ _

def unit (U : X.Opens) : LineChart (SheafOfModules.unit X.ringCatSheaf) U where
  coord _ _ := LinearEquiv.refl _ _
  compat _ _ _ := rfl

def power : (q : ℕ) → LineChart (moduleTensorPower L q) U
  | 0 => unit U
  | q + 1 => l.tensor (power q)

theorem power_change (l' : LineChart L V) (a : A ≤ U) (d : A ≤ V)
    (z : Γ(X,A)) (he : ∀ s, l'.coord _ d s = z * l.coord _ a s)
    (q : ℕ) (s : Γ(moduleTensorPower L q,A)) :
    (l'.power q).coord _ d s = z ^ q * (l.power q).coord _ a s := by
  induction q with
  | zero => rw [pow_zero, one_mul]; rfl
  | succ q ih =>
    rw [pow_succ']
    exact l.tensor_change (l.power q) l' (l'.power q) a d z (z^q) he ih s

end
end RationalCurves.LineChart
