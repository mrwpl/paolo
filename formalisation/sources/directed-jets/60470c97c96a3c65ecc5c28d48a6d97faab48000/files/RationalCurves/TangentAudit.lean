import RationalCurves.LiftedDistribution
import RationalCurves.OnRegularLocus

/-! Independent audit of the geometric inverse image for a smooth W over
B × X. The relative differential is tested on forms. V need only be
quasi-coherent, with no assumption of a global subbundle. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {X B S W : Scheme.{u}} (t : B ⟶ S) (s : X ⟶ S)
  (p : W ⟶ Limits.pullback t s) [Smooth s] [Smooth p] [Smooth t]
  {V : X.Modules} [V.IsQuasicoherent] (i : V ⟶ dualSheaf (Omega s)) [Mono i]

theorem relative_derivative_checked :
    letI := Omega_isFiniteType s
    letI := isLocallyFree_omega_of_smooth s
    let b := Limits.pullback.snd t s
    let a := Limits.pullback.fst t s
    let φ := Omega.pullbackMap b s a t (Limits.pullback.condition.symm)
    Tangent.dRel t s p ≫ (Tangent.dualPull (p ≫ b) (Omega s)).hom =
      dualSheafMap ((Scheme.Modules.pullbackComp p b).inv.app (Omega s) ≫
        (Scheme.Modules.pullback p).map φ ≫ Omega.baseChangeMap p a) := by
  have := Omega_isFiniteType s
  have := isLocallyFree_omega_of_smooth s
  intro b a φ
  rw [Tangent.dRel_comp]
  unfold Tangent.differential Tangent.productForms
  rw [Iso.trans_hom,Category.assoc]
  rfl

theorem lifted_checked :
    let b := p ≫ Limits.pullback.snd t s
    let d : dualSheaf (Omega (p ≫ Limits.pullback.fst t s)) ⟶
        (Scheme.Modules.pullback b).obj (dualSheaf (Omega s)) := Tangent.dRel t s p
    let j := (Scheme.Modules.pullback b).map i
    Mono (Limits.pullback.fst d j) ∧
    (∀ {A : W.Modules} (k : A ⟶ dualSheaf (Omega (p ≫ Limits.pullback.fst t s))),
      k ≫ d ≫ (Scheme.Modules.pullback b).map (cokernel.π i) = 0 ↔
        ∃ l : A ⟶ Limits.pullback d j, l ≫ Limits.pullback.fst d j = k) ∧
    Nonempty (Limits.pullback d j ≅ kernel
      (d ≫ (Scheme.Modules.pullback b).map (cokernel.π i))) ∧
    (ShortComplex.mk (kernel.ι (Limits.pullback.snd d j)) (Limits.pullback.snd d j)
      (kernel.condition _)).ShortExact ∧
    Nonempty (kernel (Limits.pullback.snd d j) ≅ dualSheaf (Omega p)) := by
  refine ⟨Tangent.incl_mono t s p i, ?_, ⟨Tangent.kernelIso t s p i⟩,
    Tangent.lifted_exact t s p i, ⟨Tangent.liftedVertical t s p i⟩⟩
  intro A k
  change k ≫ Tangent.quotientDifferential t s p i = 0 ↔
    ∃ l, l ≫ Tangent.incl t s p i = k
  constructor
  · intro h
    obtain ⟨l,hl⟩ := KernelFork.IsLimit.lift' (Tangent.kernel_fork t s p i) k h
    exact ⟨l,hl⟩
  · rintro ⟨l,rfl⟩
    rw [Category.assoc,Tangent.lifted_zero,comp_zero]

#check @relative_derivative_checked
#check @lifted_checked
#check @Tangent.section_exact
#print axioms InverseImage.radialIso
#print axioms InverseImage.radial_commutes
#print axioms InverseImage.sequence_exact
#print axioms InverseImage.through_subobject
#print axioms Tangent.vertical
#print axioms Tangent.onPulledForms
#print axioms Tangent.sequence
#print axioms Tangent.sequence_exact
#print axioms Tangent.onPulledForms_epi
#print axioms Tangent.verticalIso
#print axioms Tangent.dualPull
#print axioms Tangent.squareForms
#print axioms Tangent.productForms
#print axioms Tangent.differential
#print axioms Tangent.targetIso
#print axioms Tangent.dRel
#print axioms Tangent.dRel_comp
#print axioms Tangent.dRel_epi
#print axioms Tangent.radial
#print axioms Tangent.flat_mono
#print axioms Tangent.lifted
#print axioms Tangent.incl
#print axioms Tangent.onto
#print axioms Tangent.square
#print axioms Tangent.lifted_exact
#print axioms Tangent.liftedVertical
#print axioms Tangent.quotientDifferential
#print axioms Tangent.lifted_zero
#print axioms Tangent.fields_lf
#print axioms Tangent.second_mono
#print axioms Tangent.incl_mono
#print axioms Tangent.kernel_fork
#print axioms Tangent.kernelIso
#print axioms Tangent.overOpen
#print axioms Tangent.section_exact
#print axioms relative_derivative_checked
#print axioms lifted_checked

end
end RationalCurves
