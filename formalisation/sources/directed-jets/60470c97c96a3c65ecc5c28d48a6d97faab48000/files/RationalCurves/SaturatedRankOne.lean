import RationalCurves.CommonMultiple

/-! Over a noetherian factorial domain the inverse image of a line
in the generic fibre is free. Choose a maximal cyclic submodule.
The denominator of a proportionality divides its generator in every
coordinate. The divided element still lies on the line. -/

open Submodule
universe u v w
namespace RationalCurves.Primitive
noncomputable section
set_option maxHeartbeats 700000

variable {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A] [UniqueFactorizationMonoid A]
  {E : Type v} [AddCommGroup E] [Module A E] [Module.Free A E] [Module.Finite A E]
  {K : Type w} [Field K] [Algebra A K] [IsFractionRing A K]
  {F : Type*} [AddCommGroup F] [Module K F]

theorem common (p : E →ₛₗ[algebraMap A K] F) (hp : Function.Injective p)
    (W : Submodule K F) (hw : Module.finrank K W = 1)
    {x y : E} (hx : x ≠ 0) (hxW : p x ∈ W) (hyW : p y ∈ W) :
    ∃ z : E, p z ∈ W ∧ x ∈ A ∙ z ∧ y ∈ A ∙ z := by
  have hx' : (⟨p x,hxW⟩ : W) ≠ 0 := fun h => hx (hp ((congrArg Subtype.val h).trans (map_zero p).symm))
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hx').mp hw ⟨p y,hyW⟩
  obtain ⟨a,b,ha,hab,h⟩ := relation p hp (x := x) (y := y) c (congrArg Subtype.val hc)
  obtain ⟨z,hz⟩ := divisible hab h
  have ha' := (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr ha
  have hzW : p z ∈ W := by
    rw [← hz,map_smulₛₗ] at hxW
    simpa [inv_smul_smul₀ ha'] using W.smul_mem (algebraMap A K a)⁻¹ hxW
  refine ⟨z,hzW,mem_span_singleton.mpr ⟨a,hz⟩,mem_span_singleton.mpr ⟨b,?_⟩⟩
  apply smul_right_injective E ha
  change a • b • z = a • y
  rw [smul_comm,hz,h]

theorem free (p : E →ₛₗ[algebraMap A K] F) (hp : Function.Injective p)
    (W : Submodule K F) (hw : Module.finrank K W = 1)
    {D : Type*} [AddCommGroup D] [Module A D] (i : D →ₗ[A] E)
    (hi : Function.Injective i) (sat : ∀ z, z ∈ LinearMap.range i ↔ p z ∈ W) :
    Module.Free A D := by
  classical
  cases subsingleton_or_nontrivial D with
  | inl => infer_instance
  | inr h =>
    obtain ⟨v,hv⟩ := exists_ne (0 : D)
    have ht : i v ≠ 0 := fun e => hv (hi (e.trans (map_zero i).symm))
    let S := {B : Submodule A E | ∃ x : E, x ≠ 0 ∧ p x ∈ W ∧ A ∙ x = B}
    obtain ⟨_,⟨x,hx,hxW,rfl⟩,hmax⟩ := wellFounded_gt.has_min S
      ⟨_,i v,ht,(sat _).mp ⟨v,rfl⟩,rfl⟩
    obtain ⟨d,hd⟩ := (sat x).mpr hxW
    have hd0 : d ≠ 0 := fun e => hx (by rw [← hd,e,map_zero])
    haveI : Module.IsTorsionFree A D := hi.moduleIsTorsionFree i (fun a b => map_smul i a b)
    refine Module.Free.of_equiv (LinearEquiv.ofBijective (LinearMap.toSpanSingleton A D d)
      ⟨smul_left_injective A hd0,?_⟩)
    intro w
    obtain ⟨z,hzW,hxz,hwz⟩ := common p hp W hw hx hxW ((sat (i w)).mp ⟨w,rfl⟩)
    have hz : z ≠ 0 := by
      intro he
      rw [he,span_zero_singleton] at hxz
      exact hx hxz
    have hle := (span_singleton_le_iff_mem x (A ∙ z)).mpr hxz
    have he := hle.eq_or_lt.resolve_right (hmax _ ⟨z,hz,hzW,rfl⟩)
    rw [← he] at hwz
    obtain ⟨a,ha⟩ := mem_span_singleton.mp hwz
    refine ⟨a,hi ?_⟩
    change i (a • d) = i w
    rw [map_smul,hd,ha]

end
end RationalCurves.Primitive
