import RationalCurves.LiftedDistribution
import MiyaokaMori.AlgebraicGeometry.Modules.Basic.KernelSections

/-! Sections of the actual lifted distribution over arbitrary opens.
The only exactness used to pass from morphisms to sections is on the
kernel side, with no affine assumption in this step. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.Tangent
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {X B S W : Scheme.{u}} (t : B ⟶ S) (s : X ⟶ S)
  (p : W ⟶ Limits.pullback t s) [Smooth s] [Smooth p] [Smooth t]
  {V : X.Modules} [V.IsQuasicoherent] (i : V ⟶ fields s) [Mono i]
  {A : W.Opens}

theorem section_of_lift (z : Γ(fields (left t s p),A)) :
    (∃ u, (incl t s p i).app A u = z) ↔
      ∃ v, ((Scheme.Modules.pullback (right t s p)).map i).app A v = (dRel t s p).app A z := by
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨(onto t s p i).app A u,congrArg (fun a => a.app A u) (square t s p i).symm⟩
  · rintro ⟨v,h⟩
    let q := (Scheme.Modules.pullback (right t s p)).map (cokernel.π i)
    have hz : (quotientDifferential t s p i).app A z = 0 := by
      change q.app A ((dRel t s p).app A z) = 0
      rw [← h]
      have hz' : (Scheme.Modules.pullback (right t s p)).map i ≫ q = 0 := by
        unfold q
        rw [← Functor.map_comp,cokernel.condition,Functor.map_zero]
      exact congrArg (fun a => a.app A v) hz'
    obtain ⟨u,hu⟩ := exists_kernel_ι_app_eq (quotientDifferential t s p i) A z hz
    obtain ⟨l,hl⟩ := KernelFork.IsLimit.lift' (kernel_fork t s p i)
      (kernel.ι _) (kernel.condition _)
    exact ⟨l.app A u,(congrArg (fun a => a.app A u) hl).trans hu⟩

end
end RationalCurves.Tangent
