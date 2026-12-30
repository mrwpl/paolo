import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Isomorphisms

/-! The inverse image of a direct summand under a split epimorphism.
The retraction keeps the vertical direction, correcting only the part
of the projected vector transverse to the given summand. -/

universe u
namespace RationalCurves.Tangent
noncomputable section
variable {R A B V E : Type u} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup V] [Module R V]
  [AddCommGroup E] [Module R E]

theorem retract_lift (p : A →ₗ[R] B) (i : V →ₗ[R] B) (j : E →ₗ[R] A)
    (ρ : B →ₗ[R] V) (hρ : ∀ v, ρ (i v) = v) (hj : Function.Injective j)
    (e : ∀ x, (∃ y, j y = x) ↔ ∃ v, i v = p x)
    (s : B →ₗ[R] A) (hs : p ∘ₗ s = LinearMap.id) :
    ∃ r : A →ₗ[R] E, ∀ v, r (j v) = v := by
  let t := (LinearMap.id : A →ₗ[R] A) - s.comp (p - i.comp (ρ.comp p))
  have mem (x : A) : t x ∈ LinearMap.range j := by
    apply (e (t x)).mpr
    refine ⟨ρ (p x),?_⟩
    have h (b : B) : p (s b) = b := DFunLike.congr_fun hs b
    change i _ = p (x - s (p x - i (ρ (p x))))
    rw [map_sub,h,sub_sub_cancel]
  let q := LinearEquiv.ofInjective j hj
  refine ⟨q.symm.toLinearMap.comp (t.codRestrict _ mem),?_⟩
  intro v
  apply q.injective
  change q (q.symm _) = _
  rw [q.apply_symm_apply]
  apply Subtype.ext
  change j v - s (p (j v) - i (ρ (p (j v)))) = j v
  obtain ⟨w,hw⟩ := (e (j v)).mp ⟨v,rfl⟩
  rw [← hw,hρ,sub_self,map_zero,sub_zero]

end
end RationalCurves.Tangent
