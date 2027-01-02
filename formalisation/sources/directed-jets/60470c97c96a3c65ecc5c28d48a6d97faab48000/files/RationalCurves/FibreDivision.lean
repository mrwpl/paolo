import RationalCurves.FibreInjection
import MiyaokaMori.AlgebraicGeometry.Modules.Basic.ModulesSectionsLimits

/-! Exactness of restriction to the scheme-theoretic fibre. Present
its sheaf of sections on Y as the cokernel of multiplication by the
pulled-back point ideal. There is no flat base-change assumption. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TopologicalSpace Opposite
universe u
namespace RationalCurves.Fibre
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3600

variable {Y C : Scheme.{u}}

open MiyaokaMori.DualPullback

variable (p : Y ⟶ C) (c : C) (M : Y.Modules)

abbrev quotient := cokernel (mult p c M)
abbrev restrict : M ⟶ quotient p c M := cokernel.π (mult p c M)

theorem restrict_mult (U : Y.Opens) (s : Γ(moduleTensor M (J p c),U)) :
    (restrict p c M).app U ((mult p c M).app U s) = 0 := by
  rw [← ConcreteCategory.comp_apply,← Scheme.Modules.Hom.comp_app]
  exact (congrArg (fun a => Scheme.Modules.Hom.app a U s) (cokernel.condition (mult p c M)))

theorem off_zero {U : C.Opens} (v : Γ(Point.I c,U))
    (hv : (Point.incl c).app U v = (1 : Γ(C,U))) {A : Y.Opens} (h : A ≤ p ⁻¹ᵁ U)
    (s : Γ(M,A)) : (restrict p c M).app A s = 0 := by
  obtain ⟨t,rfl⟩ := off_surj p c M v hv h s
  exact restrict_mult p c M A t

variable [M.IsLineBundle] [Mono (mult p c M)]

theorem sequence : (ShortComplex.cokernelSequence (mult p c M)).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact _)
    (show Mono (mult p c M) from inferInstance) inferInstance

theorem divide_kernel {U : C.Opens} {u : Γ(Point.I c,U)} (f : IsFrame (Point.I c) U u)
    (s : Γ(M,p ⁻¹ᵁ U)) (e : (restrict p c M).app (p ⁻¹ᵁ U) s = 0) :
    ∃ t : Γ(M,p ⁻¹ᵁ U), p.app U ((Point.incl c).app U u) • t = s := by
  have h := (sequence p c M).exact.map_of_mono_of_preservesKernel
    (sectionsFunctor (p ⁻¹ᵁ U)) (sequence p c M).mono_f inferInstance
  obtain ⟨z,hz⟩ := (ShortComplex.ab_exact_iff _).mp h s e
  change (mult p c M).app (p ⁻¹ᵁ U) z = s at hz
  obtain ⟨t,ht⟩ := divide M (isFrame_unitSec_pullback p _ f) z
  exact ⟨t,(pulled p c M t u).symm.trans ((congrArg ((mult p c M).app (p ⁻¹ᵁ U)) ht).trans hz)⟩

end
end RationalCurves.Fibre
