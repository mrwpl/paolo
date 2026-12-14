import StacksFrontier.AlgebraicGeometry.IdealOfClosedSubscheme.Basic
import StacksFrontier.AlgebraicGeometry.NonvanishingPullback.GlobalSections
import StacksFrontier.AlgebraicGeometry.ProjInclusionDegreeSection.Unit

open AlgebraicGeometry CategoryTheory

universe u

namespace FanoThreefolds.PanelE

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem projected_pullback_unit {X Y : Scheme.{u}} (f : X ⟶ Y) (L : Y.Modules)
    (t : Γ(L,⊤)) :
    pullbackGlobalSections f L t = Stacks.AlgebraicGeometry.PullbackUnit.pullbackSection f L t :=
  Stacks.NonvanishingPullback.pullbackGlobalSections_eq_pullbackGlobalSection f L t

/-- Pull back a supplied polarization isomorphism along a further morphism.
The resulting isomorphism respects every actual ambient global section, also
when the ambient map is presented by an equal, differently associated composite. -/
theorem projected_pullback_polarization_sections {V X P : Scheme.{u}}
    (g : V ⟶ X) (j : X ⟶ P) (q : V ⟶ P) (triangle : q = g ≫ j)
    (L : P.Modules) (H : X.Modules) (e : (Scheme.Modules.pullback j).obj L ≅ H) :
    ∃ eV : (Scheme.Modules.pullback q).obj L ≅ (Scheme.Modules.pullback g).obj H,
      ∀ b : Γ(L,⊤), eV.hom.app ⊤ (pullbackGlobalSections q L b) =
        pullbackGlobalSections g H (e.hom.app ⊤ (pullbackGlobalSections j L b)) := by
  subst q
  let c := ((Scheme.Modules.pullbackComp g j).app L).symm
  refine ⟨c ≪≫ (Scheme.Modules.pullback g).mapIso e,?_⟩
  intro b
  have comp : c.hom.app ⊤ (pullbackGlobalSections (g ≫ j) L b) =
      pullbackGlobalSections g _ (pullbackGlobalSections j L b) := by
    simp only [projected_pullback_unit]
    exact Stacks.AlgebraicGeometry.PullbackUnit.pullbackComp_inv_pullbackSection g j L b
  change ((Scheme.Modules.pullback g).map e.hom).app ⊤
    (c.hom.app ⊤ (pullbackGlobalSections (g ≫ j) L b)) = _
  rw [comp]
  exact (Stacks.AlgebraicGeometry.IdealOfClosedSubscheme.pullbackGlobalSections_naturality
    g e.hom (pullbackGlobalSections j L b)).symm

/-- The three-arrow presentation used for the free open, the image and the
ambient projective space. Neither the free-open inclusion nor the image map
requires any extra geometric property for this section comparison. -/
theorem projected_restricted_polarization_sections {V X Y P : Scheme.{u}}
    (g : V ⟶ X) (f : X ⟶ Y) (i : Y ⟶ P) (L : P.Modules) (H : X.Modules)
    (e : (Scheme.Modules.pullback (f ≫ i)).obj L ≅ H) :
    ∃ eV : (Scheme.Modules.pullback ((g ≫ f) ≫ i)).obj L ≅ (Scheme.Modules.pullback g).obj H,
      ∀ b : Γ(L,⊤), eV.hom.app ⊤ (pullbackGlobalSections ((g ≫ f) ≫ i) L b) =
        pullbackGlobalSections g H (e.hom.app ⊤ (pullbackGlobalSections (f ≫ i) L b)) :=
  projected_pullback_polarization_sections g (f ≫ i) ((g ≫ f) ≫ i) (Category.assoc g f i) L H e

end FanoThreefolds.PanelE
