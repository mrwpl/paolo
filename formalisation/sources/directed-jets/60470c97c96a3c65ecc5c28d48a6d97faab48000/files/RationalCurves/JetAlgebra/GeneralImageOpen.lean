import RationalCurves.JetAlgebra.ProjectiveImageCurve

/-! Delete the proper closed image of the exceptional source locus.
This elementary curve argument is adapted from GeneralImagePoint, with narrow
imports so no historical bend-and-break or positivity proof is imported. -/

open CategoryTheory AlgebraicGeometry TopologicalSpace
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem nonconstant_generic_image_not_closed {R X : Scheme.{u}} [IsIntegral R]
    (f : R ⟶ X) (hn : ∃ a b, f a ≠ f b) :
    ¬IsClosed ({f (genericPoint R)} : Set X) := by
  intro hc
  have h (x : R) : f x = f (genericPoint R) :=
    ((genericPoint_specializes x).map f.continuous).mem_closed hc rfl
  obtain ⟨a,b,hab⟩ := hn
  exact hab ((h a).trans (h b).symm)

theorem source_open_to_image_open {R Y : Scheme.{u}} [IsIntegral R]
    (hR : topologicalKrullDim R = 1) (g : R ⟶ Y)
    [Surjective g] [UniversallyClosed g] (hn : ∃ a b, g a ≠ g b)
    (T : R.Opens) (hT : genericPoint R ∈ T) :
    ∃ W : Y.Opens, (W : Set Y).Nonempty ∧
      ∀ y ∈ W, IsClosed ({y} : Set Y) →
        ∃ c ∈ T, g c = y ∧ IsClosed ({c} : Set R) := by
  have nc := nonconstant_generic_image_not_closed g hn
  refine ⟨⟨(g '' (T : Set R)ᶜ)ᶜ,(g.isClosedMap _ T.isOpen.isClosed_compl).isOpen_compl⟩,
    ⟨g (genericPoint R),?_⟩,?_⟩
  · rintro ⟨z,hz,he⟩
    apply nc
    have hzη : z ≠ genericPoint R := by rintro rfl; exact hz hT
    have hc := g.isClosedMap _ (curve_closed_off_generic hR hzη)
    rwa [Set.image_singleton,he] at hc
  · intro y hy hc
    obtain ⟨z,rfl⟩ := g.surjective y
    refine ⟨z,Classical.byContradiction (fun hz => hy ⟨z,hz,rfl⟩),rfl,?_⟩
    exact curve_closed_off_generic hR (by rintro rfl; exact nc hc)

end
end RationalCurves.JetAlgebra
