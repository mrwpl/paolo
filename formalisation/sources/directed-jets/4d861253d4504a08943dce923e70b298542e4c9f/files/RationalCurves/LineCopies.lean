import RationalCurves.SheafFrames
import MiyaokaMori.AlgebraicGeometry.Modules.Basic.BiproductSections

/-! Frames of the actual finite direct sums of a line bundle. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Module
universe u v
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {Y : Scheme.{u}} {U V A B : Y.Opens} {L : Y.Modules}
  {x : Γ(L,U)} {y : Γ(L,V)} (h : IsFrame L U x) (r : ℕ)

abbrev copies (L : Y.Modules) (r : ℕ) := ⨁ fun _ : Fin r => L

namespace Copies

def projections (L : Y.Modules) (r : ℕ) (A : Y.Opens) :
    Γ(copies L r,A) ≃ₗ[Γ(Y,A)] (Fin r → Γ(L,A)) :=
  LinearEquiv.ofBijective
    ({ toFun := fun s j => (biproduct.π (fun _ : Fin r => L) j).app A s
       map_add' := fun s t => funext fun j => map_add ((biproduct.π (fun _ : Fin r => L) j).app A).hom s t
       map_smul' := fun c s => funext fun j => Hom.app_smul (biproduct.π (fun _ : Fin r => L) j) c s } :
        Γ(copies L r,A) →ₗ[Γ(Y,A)] (Fin r → Γ(L,A)))
    (biproduct_sections_bijective _ _)

def coordinates (h : IsFrame L U x) (a : A ≤ U) :
    Γ(copies L r,A) ≃ₗ[Γ(Y,A)] (Fin r → Γ(Y,A)) :=
  (projections L r A).trans (LinearEquiv.piCongrRight fun _ => h.coordEquiv a)

theorem coordinates_res (h : IsFrame L U x) (a : A ≤ U) (e : B ≤ A)
    (s : Γ(copies L r,A)) (j : Fin r) :
    coordinates r h (e.trans a) ((copies L r).res e s) j =
      restriction e (coordinates r h a s j) := by
  let p := biproduct.π (fun _ : Fin r => L) j
  change h.coord (e.trans a) (p.app B ((copies L r).res e s)) = restriction e (h.coord a (p.app A s))
  exact (congrArg (h.coord (e.trans a)) (PresheafOfModules.naturality_apply p.val
    (homOfLE e).op s)).trans (h.coord_map e a _)

def basis (h : IsFrame L U x) (a : A ≤ U) :
    Basis (Fin r) Γ(Y,A) Γ(copies L r,A) := Basis.ofEquivFun (coordinates r h a)

def frame (h : IsFrame L U x) : BundleFrame (copies L r) U (Fin r) where
  basis _ a := basis r h a
  compat a e j := by
    apply (basis r h (e.trans a)).repr.injective
    ext z
    refine (coordinates_res r h a e _ z).trans ?_
    change restriction e ((basis r h a).repr (basis r h a j) z) =
      (basis r h (e.trans a)).repr (basis r h (e.trans a) j) z
    rw [Basis.repr_self_apply,Basis.repr_self_apply]
    split <;> simp

end Copies
end
end RationalCurves
