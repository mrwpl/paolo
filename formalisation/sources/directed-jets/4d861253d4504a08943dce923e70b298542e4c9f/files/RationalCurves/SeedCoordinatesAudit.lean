import RationalCurves.PulledSeedFrame

/-! The seed-coordinate equality is checked directly against the original sections of the embedding. -/
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves
open Cone
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 3600

variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] {d : Data i} {n r k : ℕ}

variable {C Z : Scheme.{u}} (f : C ⟶ X) (g : Z ⟶ C)
    (P : d.Param n r k) {A : C.Opens} (a : A ≤ f ⁻¹ᵁ P.patch.c.base) {D : Z.Opens} (b : D ≤ g ⁻¹ᵁ A)

theorem coordinates_expanded (j : Fin (d.N+1)) :
    ((Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback f).obj (M d.e))).res
        (le_top : D ≤ ⊤)
        (sectionPullbackAlong g (sectionPullbackAlong f (coordinate d.e j))) =
      (g.appLE A D b).hom ((f.appLE _ A a).hom (P.patch.c.σ (P.patch.w j))) •
        pullbackSectionsOn g (d.curveLine f) A D b ((d.curveLine f).res a (P.generator f)) :=
  P.seed_formula f g a b j

#check coordinates_expanded
#check Cone.Data.seed_spans
#check Cone.Data.Chart.initial_eq
#print axioms Cone.top_restrict
#print axioms Cone.id_transfer
#print axioms Cone.seed_tot
#print axioms Cone.Data.Chart.initial
#print axioms Cone.Data.Chart.initial_eq
#print axioms Cone.Data.Chart.initial_section
#print axioms Cone.Data.seedAlong
#print axioms Cone.Data.seed_spans
#print axioms Cone.Data.Param.base_coordinate
#print axioms Cone.Data.Param.seed_formula
#print axioms coordinates_expanded
end
end RationalCurves
