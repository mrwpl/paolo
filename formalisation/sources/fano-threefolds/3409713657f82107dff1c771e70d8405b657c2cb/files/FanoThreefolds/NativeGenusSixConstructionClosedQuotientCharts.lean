import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import StacksFrontier.AlgebraicGeometry.Curves.GenusZeroPositiveDegree.PlaneConic

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace FanoThreefolds.PanelE.GenusSix.DirectionChart

/-- Quotient presentations, with their maps on the original base, identify both
the ambient closed immersion and its scheme-theoretic image ideal. -/
theorem closed_image_of_quotient_charts {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffineHom f]
    (D : Y.IdealSheafData) {ι : Type*} (U : ι → Y.affineOpens)
    (cover : ⨆ a, (U a).1 = ⊤)
    (charts : ∀ a, ∃ e : Γ(Y,(U a).1) ⧸ D.ideal (U a) ≃+* Γ(X,f ⁻¹ᵁ (U a).1),
      ∀ v : Γ(Y,(U a).1), e (Ideal.Quotient.mk _ v) = f.app (U a).1 v) :
    IsClosedImmersion f ∧ f.ker = D := by
  classical
  choose E value using charts
  have onto (a : ι) : Function.Surjective (f.app (U a).1) := by
    intro b
    obtain ⟨z, hz⟩ := (E a).surjective b
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨v, (value a v).symm.trans hz⟩
  constructor
  · refine IsZariskiLocalAtTarget.of_iSup_eq_top (fun a => (U a).1) cover fun a => ?_
    let W := (U a).1
    letI : IsAffine W.toScheme := (U a).2
    letI : IsAffine (f ⁻¹ᵁ W).toScheme := (U a).2.preimage f
    change IsClosedImmersion (f ∣_ W)
    apply IsClosedImmersion.of_surjective_of_isAffine
    change Function.Surjective ((f ∣_ W).app ⊤)
    rw [morphismRestrict_app']
    refine PlaneConic.surjective_appLE_congr f (Scheme.Opens.ι_image_top W).symm
      (Scheme.Opens.ι_image_top _).symm le_rfl _ ?_
    rw [← Scheme.Hom.app_eq_appLE]
    exact onto a
  · apply Scheme.IdealSheafData.ext_of_iSup_eq_top U cover
    intro a
    rw [Scheme.Hom.ker_apply]
    ext v
    change f.app (U a).1 v = 0 ↔ v ∈ D.ideal (U a)
    constructor
    · intro hv
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      apply (E a).injective
      exact (value a v).trans (hv.trans (map_zero (E a)).symm)
    · intro hv
      exact (value a v).symm.trans
        ((congrArg (E a) (Ideal.Quotient.eq_zero_iff_mem.mpr hv)).trans (map_zero (E a)))

end FanoThreefolds.PanelE.GenusSix.DirectionChart
