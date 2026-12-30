import RationalCurves.WeightedDeterminantLine

/-! Expanded audit on actual exterior powers over a coefficient ring. -/

open Module PiTensorProduct DirectSum exteriorPower
open scoped Classical TensorProduct
namespace RationalCurves.Weights
noncomputable section

variable {k r : ℕ} [NeZero k] [NeZero r] {R T : Type*} [CommRing R] [AddCommGroup T]
  [Module R T] (W : Weights k) (m : ℕ)

local instance expandedGroup :
    AddCommGroup
      (⨁ d : {i : Fin k → ℕ // ∑ q, W.w q * i q = m},
        ⨂[R] q : Fin k,
          ↥((LinearMap.range (SymmetricAlgebra.ι R (Dual R T))) ^ (d.val q))) :=
  Module.addCommMonoidToAddCommGroup R

def exteriorPresentation (b : Basis (Fin r) R T) :
    (⋀[R]^(Fintype.card (W.Mon r m))
      (⨁ d : {i : Fin k → ℕ // ∑ q, W.w q * i q = m},
        ⨂[R] q : Fin k,
          ↥((LinearMap.range (SymmetricAlgebra.ι R (Dual R T))) ^ (d.val q)))) ≃ₗ[R]
      (⨂[R] _ : Fin (∑ M : W.Mon r m, ∑ q : Fin k, M.exp (q, (0 : Fin r))),
        ((⋀[R]^r T) →ₗ[R] R)) :=
  W.determinantLine m b

theorem exterior_checked (b c : Basis (Fin r) R T) :
    W.exteriorPresentation m b = W.exteriorPresentation m c :=
  W.determinantLine_independent m b c

theorem exterior_action_checked (b c : Basis (Fin r) R T)
    (v : ⋀[R]^(W.count r m) (W.space R r m)) :
    exteriorPower.map (W.count r m)
        ((W.tensorEquiv m b).symm.trans (W.tensorEquiv m c)).toLinearMap v =
      (Matrix.of fun i j => b.repr (c j) i).det ^
        (∑ M : W.Mon r m, ∑ q : Fin k, M.exp (q, (0 : Fin r))) • v :=
  LinearMap.congr_fun (W.tensor_top_map b m c) v

#check @topFrame
#check @exteriorPresentation
#check @exterior_checked
#check @exterior_action_checked
#print axioms top_generator
#print axioms topFrame
#print axioms top_map
#print axioms tensor_top_map
#print axioms tensorTopFrame_change
#print axioms dualTop_change
#print axioms dualPowerFrame_change
#print axioms determinantLine
#print axioms determinantLine_independent
#print axioms exteriorPresentation
#print axioms exterior_checked
#print axioms exterior_action_checked

end
end RationalCurves.Weights
