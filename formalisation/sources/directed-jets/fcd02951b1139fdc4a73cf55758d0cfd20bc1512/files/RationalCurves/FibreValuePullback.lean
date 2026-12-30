import RationalCurves.LocalFibreValue
import RationalCurves.CoordinatePullback
import MiyaokaMori.AlgebraicGeometry.Modules.Pullback.SectionPullbackNotZeroAt

/-! Vanishing in the fibre is preserved and reflected by pullback on
arbitrary opens. Local adaptations of Modules/Pullback/SectionPullbackNotZeroAt
and Proj/ProjectiveSpace/Stacks01ne, MiyaokaMori (frenzymath, Apache-2.0,
19bb10861c147ef393d002cdb03489130b653880). -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry CategoryTheory.MonoidalCategory TensorProduct
universe u
namespace RationalCurves.Value
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 3800

variable {X Y : Scheme.{u}} {M : Y.Modules} {U : Y.Opens} {W : X.Opens}
    (g : X ⟶ Y) (s : Γ(M,U)) (x : X)

theorem zeroAt_unit (hx : g x ∈ U) :
    zeroAt (M := (Scheme.Modules.pullback g).obj M) (U := g ⁻¹ᵁ U)
      (((pullbackPushforwardAdjunction g).unit.app M).app U s :
      Γ((Scheme.Modules.pullback g).obj M,g ⁻¹ᵁ U)) x hx ↔ zeroAt s (g x) hx := by
  letI := modulePullbackStalkAlgebra g x
  have hgerm :
      (((Scheme.Modules.pullback g).obj M).presheaf.germ (g ⁻¹ᵁ U) x hx).hom
        (((pullbackPushforwardAdjunction g).unit.app M).app U s) =
        modulePullbackStalkUnit g M x ((M.presheaf.germ U (g x) hx).hom s) :=
    (modulePullbackStalkUnitAddHom_germ g M x U hx s).symm
  unfold zeroAt
  rw [hgerm]
  constructor
  · intro hzero'
    have hmem :=
      Submodule.mem_map_of_mem (f :=
        ((MiyaokaMori.PullbackStalkTensor.modulePullbackStalkTensorEquiv g M x).symm :
          modulePullbackStalk g M x →ₗ[X.presheaf.stalk x]
            modulePullbackStalkTensor g M x)) hzero'
    rw [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range] at hmem
    -- the inverse computes the image of the unit as `1 ⊗ s_{g x}`
    have hinv :
        ((MiyaokaMori.PullbackStalkTensor.modulePullbackStalkTensorEquiv g M x).symm :
            modulePullbackStalk g M x →ₗ[X.presheaf.stalk x]
              modulePullbackStalkTensor g M x)
          (modulePullbackStalkUnit g M x
            ((M.presheaf.germ U (g x) hx).hom s)) =
        (1 : X.presheaf.stalk x) ⊗ₜ[Y.presheaf.stalk (g x)]
          ((M.presheaf.germ U (g x) hx).hom s) :=
      MiyaokaMori.PullbackStalkTensor.modulePullbackStalkTensorInverse_unit g M x _
    rw [hinv] at hmem
    exact MiyaokaMori.BaseChangeFiberDescent.mem_maximalIdeal_smul_of_one_tmul
      (g.stalkMap x).hom _ hmem
  · have hle : (IsLocalRing.maximalIdeal (Y.presheaf.stalk (g x))) •
          (⊤ : Submodule (Y.presheaf.stalk (g x)) (M.presheaf.stalk (g x))) ≤
        Submodule.comap (modulePullbackStalkUnit g M x)
          ((IsLocalRing.maximalIdeal (X.presheaf.stalk x)) •
            (⊤ : Submodule (X.presheaf.stalk x) (modulePullbackStalk g M x))) := by
      refine Submodule.smul_le.2 (fun r hr n _ => ?_)
      rw [Submodule.mem_comap, LinearMap.map_smulₛₗ]
      exact Submodule.smul_mem_smul (map_nonunit _ r hr) Submodule.mem_top
    exact fun h => hle h

theorem zeroAt_pull (a : W ≤ g ⁻¹ᵁ U) (hx : x ∈ W) :
    zeroAt (pullbackSectionsOn g M U W a s) x hx ↔ zeroAt s (g x) (a hx) := by
  let t : Γ((Scheme.Modules.pullback g).obj M,g ⁻¹ᵁ U) :=
    ((pullbackPushforwardAdjunction g).unit.app M).app U s
  exact (zeroAt_res t a x hx).trans (zeroAt_unit g s x (a hx))

end
end RationalCurves.Value
