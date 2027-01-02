import RationalCurves.TwistedEquations
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

/-! A character which kills all functions vanishing at a closed
point has the prescribed centre. Track the structure map to K too. -/

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
universe u
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3900
open AffinePoint Cone

namespace Specialize
variable {K : Type u} [Field K] {Y : Scheme.{u}} {A : Y.Opens} (ha : IsAffineOpen A)

theorem centre (z : Y) (hz : z ∈ A) (hc : IsClosed ({z} : Set Y)) (α : Γ(Y,A) →+* K)
    (hα : ∀ b : Γ(Y,A), z ∉ Y.basicOpen b → α b = 0) (x : space K) :
    point ha α x = z := by
  obtain ⟨q,rfl⟩ := show z ∈ Set.range ha.fromSpec by rw [ha.range_fromSpec]; exact hz
  have e : q ⤳ Spec.map (CommRingCat.ofHom α) x := by
    apply (PrimeSpectrum.le_iff_specializes _ _).mp
    intro b hb
    change α b ∈ x.asIdeal
    rw [hα b (by
      change q ∉ ha.fromSpec ⁻¹ᵁ Y.basicOpen b
      rw [ha.fromSpec_preimage_basicOpen]
      exact fun a => a hb)]
    exact x.asIdeal.zero_mem
  exact (e.map ha.fromSpec.continuous).mem_closed hc rfl

variable [Y.Over (Spec (CommRingCat.of K))]

include ha in
theorem finite (K : Type u) [Field K] [Y.Over (Spec (CommRingCat.of K))]
    [LocallyOfFiniteType (overField K Y)] : (fieldOn K A).FiniteType := by
  have e := (overField K Y).finiteType_appLE (isAffineOpen_top _) ha (le_top : A ≤ ⊤)
  exact e.comp (RingHom.FiniteType.of_surjective _
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of K)).inv).surjective)

theorem above_field (α : Γ(Y,A) →+* K) (hα : α.comp (fieldOn K A) = RingHom.id K) :
    point ha α ≫ overField K Y = 𝟙 _ := by
  rw [along ha (overField K Y) (isAffineOpen_top _) le_top]
  let X := Spec (CommRingCat.of K)
  have e : α.comp ((overField K Y).appLE ⊤ A le_top).hom =
      (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom := by
    apply RingHom.ext
    intro a
    have t := DFunLike.congr_fun hα ((Scheme.ΓSpecIso (CommRingCat.of K)).hom a)
    change α ((overField K Y).appLE ⊤ A le_top ((Scheme.ΓSpecIso (CommRingCat.of K)).inv
      ((Scheme.ΓSpecIso (CommRingCat.of K)).hom a))) = _ at t
    have he : (Scheme.ΓSpecIso (CommRingCat.of K)).inv
        ((Scheme.ΓSpecIso (CommRingCat.of K)).hom a) = a :=
      ConcreteCategory.congr_hom (Scheme.ΓSpecIso (CommRingCat.of K)).hom_inv_id a
    rw [he] at t
    exact t
  rw [e,point,IsAffineOpen.fromSpec_top]
  change Spec.map (Scheme.ΓSpecIso (CommRingCat.of K)).hom ≫ _ = _
  rw [SpecMap_ΓSpecIso_hom]
  exact X.isoSpec.hom_inv_id

end Specialize
end
end RationalCurves
