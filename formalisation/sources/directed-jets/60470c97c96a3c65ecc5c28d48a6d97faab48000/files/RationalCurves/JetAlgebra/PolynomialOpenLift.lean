import RationalCurves.NeighbourhoodOfZero

/-! Shrink an actual polynomial parameter line into an open containing
its prescribed origin. The original marked morphism is preserved exactly. -/

open CategoryTheory AlgebraicGeometry
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

theorem polynomial_lift_open {K : Type u} [Field K] {Y : Scheme.{u}}
    (U : Y.Opens) (z : Extension.Line K ⟶ Y)
    (s : Spec (CommRingCat.of K) ⟶ U.toScheme)
    (hs : Extension.origin K ≫ z = s ≫ U.ι) :
    ∃ p : Polynomial K, p ≠ 0 ∧
      ∃ o : Spec (CommRingCat.of K) ⟶ Extension.patch p,
        o ≫ Extension.onLine p = Extension.origin K ∧
      ∃ g : Extension.patch p ⟶ U.toScheme,
        g ≫ U.ι = Extension.onLine p ≫ z ∧ o ≫ g = s := by
  have hU (t : Spec (CommRingCat.of K)) : Extension.origin K t ∈ z ⁻¹ᵁ U := by
    change (Extension.origin K ≫ z) t ∈ U
    rw [hs]
    exact (s t).property
  obtain ⟨p,hp,hpU,o,ho⟩ := Extension.near_zero (z ⁻¹ᵁ U) hU
  have hr : Set.range (Extension.onLine p ≫ z) ⊆ Set.range U.ι := by
    rintro _ ⟨t,rfl⟩
    exact ⟨⟨_,hpU t⟩,rfl⟩
  let g := IsOpenImmersion.lift U.ι (Extension.onLine p ≫ z) hr
  have hg : g ≫ U.ι = Extension.onLine p ≫ z := IsOpenImmersion.lift_fac _ _ _
  refine ⟨p,hp,o,ho,g,hg,?_⟩
  apply (cancel_mono U.ι).mp
  rw [Category.assoc,hg,← Category.assoc,ho,hs]

end
end RationalCurves.JetAlgebra
