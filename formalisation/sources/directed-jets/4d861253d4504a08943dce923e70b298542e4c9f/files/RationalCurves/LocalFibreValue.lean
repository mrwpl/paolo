import RationalCurves.FrameDivision
import MiyaokaMori.AlgebraicGeometry.Modules.SectionIsZeroAt

/-! Fibre values for sections on arbitrary opens. Homomorphism argument
adapted from MiyaokaMori SectionIsZeroAtIso.lean (frenzymath, Apache-2.0,
19bb10861c147ef393d002cdb03489130b653880). -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry CategoryTheory.MonoidalCategory TensorProduct
universe u
namespace RationalCurves.Value
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 3800

variable {X : Scheme.{u}} {M N : X.Modules} {U W : X.Opens}

def zeroAt (s : Γ(M,U)) (x : X) (hx : x ∈ U) : Prop :=
  M.presheaf.germ U x hx s ∈ (IsLocalRing.maximalIdeal (X.presheaf.stalk x)) •
    (⊤ : Submodule (X.presheaf.stalk x) (M.stalk x))

theorem zeroAt_top (s : Γ(M,⊤)) (x : X) :
    zeroAt s x trivial ↔ IsZeroAt s x := Iff.rfl

theorem zeroAt_res (s : Γ(M,U)) (h : W ≤ U) (x : X) (hx : x ∈ W) :
    zeroAt (M.res h s) x hx ↔ zeroAt s x (h hx) := by
  unfold zeroAt
  rw [res, TopCat.Presheaf.germ_res_apply]

theorem zeroAt_map (φ : M ⟶ N) (s : Γ(M,U)) (x : X) (hx : x ∈ U)
    (h : zeroAt s x hx) : zeroAt (φ.app U s) x hx := by
  have hle : (IsLocalRing.maximalIdeal (X.presheaf.stalk x)) •
        (⊤ : Submodule (X.presheaf.stalk x) (M.stalk x)) ≤
      Submodule.comap (moduleStalkMap X x φ)
        ((IsLocalRing.maximalIdeal (X.presheaf.stalk x)) •
          (⊤ : Submodule (X.presheaf.stalk x) (N.stalk x))) := by
    refine Submodule.smul_le.2 (fun r hr n _ => ?_)
    rw [Submodule.mem_comap, LinearMap.map_smul]
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  unfold zeroAt
  rw [← moduleStalkMap_germ X x φ U hx]
  exact hle h

theorem zeroAt_iso (e : M ≅ N) (s : Γ(M,U)) (x : X) (hx : x ∈ U) :
    zeroAt (e.hom.app U s) x hx ↔ zeroAt s x hx := by
  refine ⟨fun h => ?_,zeroAt_map e.hom s x hx⟩
  have h' := zeroAt_map e.inv _ x hx h
  have eq : e.inv.app U (e.hom.app U s) = s :=
    congrArg (fun f : M ⟶ M => f.app U s) e.hom_inv_id
  rwa [eq] at h'

end
end RationalCurves.Value
