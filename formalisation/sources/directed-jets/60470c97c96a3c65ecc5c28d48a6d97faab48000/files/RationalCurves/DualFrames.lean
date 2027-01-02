import RationalCurves.FullTangentFrame
import RationalCurves.ScalarFrameMatrix
import RationalCurves.WeightedAmbient
import MiyaokaMori.AlgebraicGeometry.Modules.Dual.DualSheafOld

/-! The precise dual generators, including their values after changing
the trivialization of the common line. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.Ambient
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

variable {C : Scheme.{u}} (L : C.Modules) [L.IsLineBundle] (k r : ℕ)

variable {U A V : C.Opens} {L} {x : Γ(L,U)} {y : Γ(L,V)}
  (h : IsFrame L U x) (g : IsFrame L V y)

def dualLinear (F : C.Modules) (A : C.Opens) :
    Γ(dualSheaf F,A) ≃ₗ[Γ(C,A)] Γ(dual F,A) where
  toLinearMap := ((dualSheafIsoOld F).hom.val.app (Opposite.op A)).hom
  invFun := (dualSheafIsoOld F).inv.app A
  left_inv z := by
    change (dualSheafIsoOld F).inv.app A ((dualSheafIsoOld F).hom.app A z) = _
    rw [← ConcreteCategory.comp_apply,← Scheme.Modules.Hom.comp_app,Iso.hom_inv_id]
    rfl
  right_inv z := by
    change (dualSheafIsoOld F).hom.app A ((dualSheafIsoOld F).inv.app A z) = _
    rw [← ConcreteCategory.comp_apply,← Scheme.Modules.Hom.comp_app,Iso.inv_hom_id]
    rfl

def dualBlock (a : A ≤ U) : Module.Basis (Fin r) Γ(C,A) Γ(dual (copies L r),A) :=
  ((Copies.frame r h).dual.basis A a).map (dualLinear _ _)

theorem dualBlock_change (a : A ≤ U) (b : A ≤ V) (z : Γ(C,A))
    (e : L.res a x = z • L.res b y) (j : Fin r) :
    dualBlock r g b j = z • dualBlock r h a j := by
  unfold dualBlock
  rw [Module.Basis.map_apply,Module.Basis.map_apply,← _root_.map_smul]
  apply congrArg
  change ((Copies.frame r g).restrict b).dualBasis j =
    z • ((Copies.frame r h).restrict a).dualBasis j
  rw [BundleFrame.dualBasis_apply,BundleFrame.dualBasis_apply]
  apply dualSheaf_ext
  intro B w
  ext t
  rw [dualPair_smul,BundleFrame.coordinate,BundleFrame.coordinate]
  exact Copies.coord_factor g (w.trans a) (w.trans b) (restriction w z) h
    (by rw [← L.res_res w a,e,L.res_smul,L.res_res]; rfl)
    ((Limits.biproduct.π (fun _ : Fin r => L) j).app B t)

theorem dualBlock_res (a : A ≤ U) {B : C.Opens} (b : B ≤ A) (j : Fin r) :
    (dual (copies L r)).res b (dualBlock r h a j) = dualBlock r h (b.trans a) j := by
  unfold dualBlock
  rw [Module.Basis.map_apply,Module.Basis.map_apply]
  have hu := Pfaffian.res_apply (dualSheafIsoOld (copies L r)).hom b
    ((Copies.frame r h).dual.basis A a j)
  rw [BundleFrame.compat] at hu
  exact hu.symm

end
end RationalCurves.Ambient
