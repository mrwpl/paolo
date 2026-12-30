import Mathlib.RingTheory.Localization.Module

/-! Localize an actual linear retraction. We retain the comparison
on the given local modules rather than replacing their scalar rings. -/

universe u v w
namespace RationalCurves.Reflexive
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
  {D E : Type*} [AddCommGroup D] [Module A D] [AddCommGroup E] [Module A E]
  {D' E' : Type*} [AddCommGroup D'] [Module A D'] [Module B D'] [IsScalarTower A B D']
  [AddCommGroup E'] [Module A E'] [Module B E'] [IsScalarTower A B E']

theorem localize (S : Submonoid A) [IsLocalization S B]
    (f : D →ₗ[A] D') (g : E →ₗ[A] E') [IsLocalizedModule S f] [IsLocalizedModule S g]
    (i : D →ₗ[A] E) (j : D' →ₗ[B] E') (e : ∀ x, j (f x) = g (i x))
    (q : E →ₗ[A] D) (h : ∀ x, q (i x) = x) :
    ∃ r : E' →ₗ[B] D', r ∘ₗ j = LinearMap.id := by
  let p := IsLocalizedModule.map S g f q
  let r : E' →ₗ[B] D' := p.extendScalarsOfIsLocalization S B
  have h' : (r ∘ₗ j).restrictScalars A = LinearMap.id := by
    apply IsLocalizedModule.linearMap_ext S f f
    ext x
    change p (j (f x)) = f x
    rw [e,IsLocalizedModule.map_apply,h]
  exact ⟨r, LinearMap.ext (fun x => LinearMap.congr_fun h' x)⟩

end
end RationalCurves.Reflexive
