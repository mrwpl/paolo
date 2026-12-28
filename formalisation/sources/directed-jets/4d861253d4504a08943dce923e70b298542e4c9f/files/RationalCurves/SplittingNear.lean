import RationalCurves.FrameNear
import RationalCurves.RegularDistribution
import RationalCurves.RadialSheafSequence
import Mathlib.Algebra.Exact.Basic

/-! A local section of the quotient gives the subbundle chart used
in the directed jet equations. Work over the original ringed space. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.Pfaffian
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {X : Scheme.{u}} {T V E Q : X.Modules} {U : X.Opens} {x : X} {d : ℕ}

def linearSection (p : E ⟶ Q) (B : X.Opens) : Γ(E,B) →ₗ[Γ(X,B)] Γ(Q,B) :=
  (p.val.app (op B)).hom

theorem injective_section (p : E ⟶ Q) [Mono p] (B : X.Opens) :
    Function.Injective (linearSection p B) := by
  have : Mono p.val :=
    @CategoryTheory.Functor.map_mono _ _ _ _ (SheafOfModules.forget _) inferInstance _ _ p ‹_›
  exact fun _ _ h => PresheafOfModules.injective_of_mono p.val (op B) h

theorem exact_on_open (i : V ⟶ E) [Mono i] (A : X.Opens) :
    Function.Exact (linearSection i A) (linearSection (cokernel.π i) A) := by
  have : Mono (ShortComplex.cokernelSequence i).f := (inferInstance : Mono i)
  have h := ShortComplex.cokernelSequence_exact i
  obtain ⟨l,hl⟩ := h.lift' (kernel.ι (cokernel.π i)) (kernel.condition _)
  intro y
  constructor
  · intro hy
    obtain ⟨z,hz⟩ := exists_kernel_ι_app_eq (cokernel.π i) A y hy
    refine ⟨l.app A z, ?_⟩
    exact (congrArg (fun f : kernel (cokernel.π i) ⟶ E => f.app A z) hl).trans hz
  · rintro ⟨z,rfl⟩
    exact congrArg (fun f : V ⟶ cokernel i => f.app A z) (cokernel.condition i)

theorem section_near (p : E ⟶ Q) [Epi p] (hU : x ∈ U) (b : BundleFrame Q U (Fin d)) :
    ∃ A : X.Opens, x ∈ A ∧ ∀ B : X.Opens, B ≤ A →
      ∃ l : Γ(Q,B) →ₗ[Γ(X,B)] Γ(E,B), (linearSection p B) ∘ₗ l = .id := by
  choose W hW hx v hv using fun j : Fin d =>
    (epi_iff_locally_surjective_sections p).mp inferInstance U (b.basis U le_rfl j) x hU
  let A := U ⊓ ⨅ j, W j
  have hX : x ∈ A := by
    refine ⟨hU, ?_⟩
    change x ∈ ((⨅ j, W j : X.Opens) : Set X)
    rw [TopologicalSpace.Opens.coe_iInf]
    exact Set.mem_iInter.mpr hx
  refine ⟨A,hX,?_⟩
  intro B hB
  have hw (j) : B ≤ W j := hB.trans (inf_le_right.trans (iInf_le W j))
  let h : B ≤ U := hB.trans inf_le_left
  refine ⟨(b.basis B h).constr Γ(X,B) (fun j => E.res (hw j) (v j)), ?_⟩
  apply (b.basis B h).ext
  intro j
  rw [LinearMap.comp_apply, Module.Basis.constr_basis, LinearMap.id_apply]
  change p.app B (E.res _ _) = b.basis B h j
  rw [res_apply, hv]
  change Q.res (hw j) (Q.res (hW j) (b.basis U le_rfl j)) = _
  rw [Q.res_res, b.compat]

theorem split_near [IsLocallyNoetherian X] [T.IsLocallyFree] [T.IsFiniteType]
    (i : V ⟶ dualSheaf T) [Mono i] [V.IsCoherent] [(cokernel i).IsCoherent]
    (hV : Module.Free (X.presheaf.stalk x) (V.stalk x))
    (hQ : Module.Free (X.presheaf.stalk x) ((cokernel i).stalk x)) :
    x ∈ regular i := by
  obtain ⟨U,hU,r,⟨b⟩⟩ := frame_near V hV
  obtain ⟨A,hA,d,⟨c⟩⟩ := frame_near (cokernel i) hQ
  obtain ⟨W,hW,h⟩ := section_near (cokernel.π i) hA c
  refine regular_iff.mpr ⟨U ⊓ W,⟨hU,hW⟩,r,⟨b.restrict inf_le_left⟩,?_⟩
  intro B hB
  obtain ⟨l,hl⟩ := h B (hB.trans inf_le_right)
  obtain ⟨e,he,_⟩ := (exact_on_open i B).splitSurjectiveEquiv
    (injective_section i B) ⟨l,hl⟩
  refine ⟨(LinearMap.fst Γ(X,B) _ _).comp e.toLinearMap,?_⟩
  intro v
  change (e ((linearSection i B) v)).1 = v
  rw [he,LinearMap.comp_apply,LinearEquiv.coe_coe,e.apply_symm_apply]
  rfl

end
end RationalCurves.Pfaffian
