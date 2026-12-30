import RationalCurves.RadialDeterminant
import RationalCurves.AnnihilatorSheaf
import MiyaokaMori.AlgebraicGeometry.Modules.Basic.KernelSections
import MiyaokaMori.AlgebraicGeometry.Modules.Basic.ModulesExactIffLocallyLift

/-! The radial sequence on a scheme. Sections are left exact over
arbitrary opens. A finite frame of the quotient lifts after shrinking
around a given point, without a global splitting assumption. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.Radial
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {X : Scheme.{u}} {E V : X.Modules} {A B U : X.Opens} {d : ℕ}

structure Sequence (E V : X.Modules) where
  i : SheafOfModules.unit X.ringCatSheaf ⟶ E
  p : E ⟶ V
  zero : i ≫ p = 0
  exact : (ShortComplex.mk i p zero).ShortExact

namespace Sequence
variable (S : Sequence E V)

def inc (A : X.Opens) : Γ(X,A) →ₗ[Γ(X,A)] Γ(E,A) := (S.i.val.app (op A)).hom

def proj (A : X.Opens) : Γ(E,A) →ₗ[Γ(X,A)] Γ(V,A) := (S.p.val.app (op A)).hom

theorem radial_res (h : B ≤ A) : E.res h (S.inc A 1) = S.inc B 1 := by
  have hn := Pfaffian.res_apply S.i h (show Γ(X,A) from 1)
  change S.inc B (restriction (X := X) h 1) = E.res h (S.inc A 1) at hn
  rw [map_one] at hn
  exact hn.symm

theorem injective (A : X.Opens) : Function.Injective (S.inc A) := by
  have : Mono S.i := S.exact.mono_f
  have : Mono S.i.val :=
    @CategoryTheory.Functor.map_mono _ _ _ _ (SheafOfModules.forget _) inferInstance _ _ S.i ‹_›
  exact fun _ _ h => PresheafOfModules.injective_of_mono S.i.val (op A) h

theorem exact_sections (A : X.Opens) : Function.Exact (S.inc A) (S.proj A) := by
  let D := ShortComplex.mk S.i S.p S.zero
  have : Mono D.f := S.exact.mono_f
  obtain ⟨l,hl⟩ := S.exact.exact.lift' (kernel.ι S.p) (kernel.condition S.p)
  intro y
  constructor
  · intro hy
    obtain ⟨z,hz⟩ := exists_kernel_ι_app_eq S.p A y hy
    refine ⟨l.val.app (op A) z, ?_⟩
    exact (congrArg (fun f : kernel S.p ⟶ E => f.app A z) hl).trans hz
  · rintro ⟨x,rfl⟩
    exact congrArg (fun f : SheafOfModules.unit X.ringCatSheaf ⟶ V => f.val.app (op A) x) S.zero

structure Chart (U : X.Opens) (d : ℕ) where
  frame : BundleFrame V U (Fin d)
  up : Fin d → Γ(E,U)
  down : ∀ j, S.proj U (up j) = frame.basis U le_rfl j

theorem cover (h : BundleRank V d) (x : X) :
    ∃ U : X.Opens, x ∈ U ∧ Nonempty (S.Chart U d) := by
  obtain ⟨U,hU,⟨b⟩⟩ := h x
  have hp : Epi S.p := S.exact.epi_g
  choose W hW hx v hv using fun j : Fin d =>
    (epi_iff_locally_surjective_sections S.p).mp hp U (b.basis U le_rfl j) x hU
  let A := U ⊓ ⨅ j, W j
  have hA : A ≤ U := inf_le_left
  have hw (j) : A ≤ W j := inf_le_right.trans (iInf_le W j)
  have hX : x ∈ A := by
    refine ⟨hU, ?_⟩
    change x ∈ ((⨅ j, W j : X.Opens) : Set X)
    rw [TopologicalSpace.Opens.coe_iInf]
    exact Set.mem_iInter.mpr hx
  refine ⟨A,hX,⟨⟨b.restrict hA,fun j => E.res (hw j) (v j),?_⟩⟩⟩
  intro j
  change S.p.app A (E.res _ _) = b.basis A hA j
  rw [Pfaffian.res_apply, hv]
  change V.res (hw j) (V.res (hW j) (b.basis U le_rfl j)) = _
  rw [V.res_res, b.compat]

end Sequence
end
end RationalCurves.Radial
