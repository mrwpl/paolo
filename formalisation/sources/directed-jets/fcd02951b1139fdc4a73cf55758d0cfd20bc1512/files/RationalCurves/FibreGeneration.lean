import RationalCurves.FibreGluing
import RationalCurves.PointGeneration
import MiyaokaMori.AlgebraicGeometry.Modules.Coherent.CoherentStalkFinite
import Mathlib.RingTheory.Nakayama

/-! If restriction to the fibre is onto, global sections generate the
direct image at the point. The multiple left over after lifting is in
the maximal ideal times the stalk. Apply Nakayama there. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TopologicalSpace Opposite
universe u
namespace RationalCurves.Fibre
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3600

variable {Y C : Scheme.{u}}

variable (p : Y ⟶ C) (c : C) (M : Y.Modules) [M.IsLineBundle]
  [(Point.I c).IsLineBundle] [Mono (mult p c M)]
  (hc : IsClosed ({c} : Set C))
  (sur : Function.Surjective ((restrict p c M).app ⊤))

include hc sur in
theorem difference {U : C.Opens} (hx : c ∈ U) {u : Γ(Point.I c,U)}
    (hu : IsFrame (Point.I c) U u) (s : Γ((pushforward p).obj M,U)) :
    let N := (pushforward p).obj M
    ∃ v : Γ(N,⊤), ∃ t : Γ(N,U),
      N.res le_top v + (show Γ(C,U) from (Point.incl c).app U u) • t = s := by
  obtain ⟨z,hz⟩ := extend p c M hc hx s
  obtain ⟨v,rfl⟩ := sur z
  let y : Γ(M,p ⁻¹ᵁ U) := s
  have e : (restrict p c M).app (p ⁻¹ᵁ U) (y - M.res le_top v) = 0 := by
    rw [map_sub, Pfaffian.res_apply, hz, sub_self]
  obtain ⟨t,ht⟩ := divide_kernel p c M hu _ e
  refine ⟨v,t,?_⟩
  change M.res (le_top : p ⁻¹ᵁ U ≤ ⊤) v + p.app U ((Point.incl c).app U u) • t = y
  rw [ht,add_sub_cancel]

include hc sur in
theorem generates [((pushforward p).obj M).IsFiniteType] : SpansAt ((pushforward p).obj M) c := by
  let N := (pushforward p).obj M
  have hfin := finite_stalk_of_isFiniteType N c
  apply top_unique
  apply Submodule.le_of_le_smul_of_le_jacobson_bot (Module.finite_def.mp hfin)
    (IsLocalRing.maximalIdeal_le_jacobson ⊥)
  intro t _
  obtain ⟨V,hx,s,rfl⟩ := N.presheaf.exists_germ_eq t
  obtain ⟨U,hU,i,hy,u,hu⟩ := exists_affine_frame_le (Point.I c) hx
  obtain ⟨v,t,ht⟩ := difference p c M hc sur hy hu (N.res i s)
  let a : Γ(C,U) := (Point.incl c).app U u
  have ha := Point.vanishes c hc hU hy u
  refine Submodule.mem_sup.mpr ⟨N.presheaf.germ ⊤ c trivial v,
    Submodule.subset_span ⟨v,rfl⟩,C.presheaf.germ U c hy a • N.presheaf.germ U c hy t,
    Submodule.smul_mem_smul ha Submodule.mem_top,?_⟩
  have e : N.presheaf.germ U c hy (a • t) = C.presheaf.germ U c hy a • N.presheaf.germ U c hy t :=
    PresheafOfModules.germ_smul (R := C.presheaf) N.val c U hy a t
  rw [← e,← N.presheaf.germ_res_apply (homOfLE (le_top : U ≤ ⊤)) c hy v,
    ← map_add, ← N.presheaf.germ_res_apply (homOfLE i) c hy s]
  exact congrArg (N.presheaf.germ U c hy) ht

end
end RationalCurves.Fibre
