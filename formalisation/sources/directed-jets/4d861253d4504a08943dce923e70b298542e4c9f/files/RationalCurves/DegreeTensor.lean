import RationalCurves.CurveLineDegree
import MiyaokaMori.AlgebraicGeometry.Modules.Tensor.TensorRightInvertibleEquivalence

/-! Calculate degrees of tensor products from the same divisors,
including the unit, the dual line and all negative powers. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Intersection AlgebraicGeometry.Divisors
universe u
namespace RationalCurves.CurveDegree
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

variable {K : Type u} [Field K] (C : AlgebraicGeometry.Proj.SchemeOver K)
  [IsIntegral C.scheme] [IsNoetherian C.scheme] [IsProper C.toBase]
  (hC : topologicalKrullDim C.scheme ≤ 1)
  (M N : C.scheme.Modules) [M.IsLineBundle] [N.IsLineBundle]

theorem add : deg C hC (Scheme.Modules.tensor M N) = deg C hC M + deg C hC N := by
  obtain ⟨s,hs⟩ := exists_stalk_genericPoint_ne_zero M
  obtain ⟨t,ht⟩ := exists_stalk_genericPoint_ne_zero N
  obtain ⟨u,hu,e⟩ := product_divisor M N s t hs ht
  let P := presentation C M s hs
  let Q := presentation C N t ht
  let D := presentation C (Scheme.Modules.tensor M N) u hu
  have hd : D.cartier.zeroCycle hC =
      DimensionCycle.add (P.cartier.zeroCycle hC) (Q.cartier.zeroCycle hC) := by
    apply Subtype.ext
    apply Function.locallyFinsuppWithin.ext
    intro x
    change D.cartier.coefficient x =
      (P.cartier.zeroCycle hC).1 x + (Q.cartier.zeroCycle hC).1 x
    rw [CartierLocalData.zeroCycle_apply,CartierLocalData.zeroCycle_apply,
      coeff C _ D,coeff C M P,coeff C N Q]
    exact congrArg (fun a => a x) e
  rw [value C hC _ D,value C hC M P,value C hC N Q,hd,rawZeroCycleDegree_add]

theorem unit_zero : deg C hC (SheafOfModules.unit C.scheme.ringCatSheaf) = 0 := by
  let O := SheafOfModules.unit C.scheme.ringCatSheaf
  have e := congr C hC _ O (tensorUnitIso O)
  rw [add] at e
  exact (add_left_cancel (e.trans (add_zero _).symm))

theorem dual_degree : deg C hC (dual M) = - deg C hC M := by
  obtain ⟨e⟩ := SheafOfModules.IsLineBundle.tensor_dual_iso M
  have h := congr C hC _ _ e
  rw [add,unit_zero] at h
  omega

theorem power (n : ℕ) :
    deg C hC (moduleTensorPower M n) = (n : ℤ) * deg C hC M := by
  induction n with
  | zero => rw [Nat.cast_zero,zero_mul]; exact unit_zero C hC
  | succ n ih =>
    change deg C hC (Scheme.Modules.tensor M (moduleTensorPower M n)) = _
    rw [add,ih,Nat.cast_succ,add_mul,one_mul,add_comm]

theorem negative (n : ℕ) :
    deg C hC (moduleNegativePower M n) = -(n : ℤ) * deg C hC M := by
  change deg C hC (moduleTensorPower (dual M) n) = _
  rw [power,dual_degree,mul_neg,neg_mul]

end
end RationalCurves.CurveDegree
