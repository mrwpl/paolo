import RationalCurves.LocalSheafification
import RationalCurves.WedgeRestriction
import MiyaokaMori.AlgebraicGeometry.Modules.ExteriorPower.ModuleExteriorPower

/-! Trivializing the exterior power of the actual sheaf. -/

open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme.Modules Module exteriorPower
open scoped TensorProduct
universe u
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{u}} {A B U V : X.Opens} {M : X.Modules} {r : ℕ}

def wedgeRes (M : X.Modules) (r : ℕ) (h : B ≤ A) :
    (⋀[Γ(X,A)]^r Γ(M,A)) →ₛₗ[restriction (X := X) h] (⋀[Γ(X,B)]^r Γ(M,B)) where
  toFun v := exteriorRestriction X M.val r (homOfLE h).op v
  map_add' := (exteriorRestriction X M.val r (homOfLE h).op).hom.map_add
  map_smul' := (exteriorRestriction X M.val r (homOfLE h).op).hom.map_smul

theorem wedgeRes_apply (h : B ≤ A) (v : Fin r → Γ(M,A)) :
    wedgeRes M r h (ιMulti _ _ v) = ιMulti _ _ (sectionRes M h ∘ v) :=
  exteriorRestriction_mk X M.val r (homOfLE h).op v

def BundleFrame.detPre (b : BundleFrame M U (Fin r)) :
    PreLine (moduleExteriorPresheaf X M.val r) U where
  coord V h := Weights.topFrame (b.basis V h)
  compat a h x := by
    change Weights.topFrame (b.basis _ (h.trans a)) (wedgeRes M r h x) = _
    rw [Weights.wedge_restrict_unique _ (b.basis _ a) (b.basis _ (h.trans a))
      (sectionRes M h) (b.compat a h) (wedgeRes M r h) (wedgeRes_apply h)]
    exact Weights.restrictLine_apply _ _ _ x

def BundleFrame.detChart (b : BundleFrame M U (Fin r)) :
    LineChart (moduleExteriorPower X M r) U := b.detPre.chart

theorem BundleFrame.det_change (b : BundleFrame M U (Fin r)) (c : BundleFrame M V (Fin r))
    (a : A ≤ U) (d : A ≤ V) (s : Γ(moduleExteriorPower X M r,A)) :
    c.detChart.coord A d s =
      ((c.basis A d).toMatrix (b.basis A a)).det * b.detChart.coord A a s :=
  PreLine.transition b.detPre c.detPre a d _
    (Weights.topFrame_change (b.basis A a) (c.basis A d)) s

end
end RationalCurves
