import RationalCurves.SeedCoordinates
import RationalCurves.AmbientPolarization
import RationalCurves.RadialPowers
import RationalCurves.SectionFamilyMono

/-! The seed used for the proportionality test is the actual
pulled homogeneous coordinate tuple of the given embedding. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MiyaokaMori.DualPullback
open scoped AlgebraicGeometry
universe u
namespace RationalCurves.Cone
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 3600

variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] {d : Data i} {n r k : ℕ}
namespace Data
variable (d) {C Z : Scheme.{u}} (f : C ⟶ X) (g : Z ⟶ C)

def seedAlong (j : Fin (d.N+1)) :
    Γ((Scheme.Modules.pullback g).obj (d.curveLine f),⊤) :=
  sectionPullbackAlong g (sectionPullbackAlong f (coordinate d.e j))

theorem seed_spans : Ambient.Radial.Spans (d.seedAlong f g) := by
  intro z
  obtain ⟨j,hj⟩ := coordinates_nonzero d.e (f (g z))
  have hn := not_isZeroAt_sectionPullbackAlong g (d.curveLine f)
    (sectionPullbackAlong f (coordinate d.e j)) z
    (not_isZeroAt_sectionPullbackAlong f (M d.e) (coordinate d.e j) (g z) hj)
  exact ⟨_,hn,j,isFrame_res_nonvanishingLocus _ _⟩

variable {d}
namespace Param
variable (P : d.Param n r k) {A : C.Opens} (a : A ≤ f ⁻¹ᵁ P.patch.c.base)

theorem base_coordinate (j : Fin (d.N+1)) :
    (d.curveLine f).res (le_top : A ≤ ⊤) (sectionPullbackAlong f (coordinate d.e j)) =
      P.coeffs f a (P.patch.seedValues j) • (d.curveLine f).res a (P.generator f) := by
  rw [top_restrict _ _ f a,P.patch.initial_section,pullbackSectionsOn_smul_native,
    P.generator_res f a le_rfl a, res_self]
  rfl

theorem seed_formula {D : Z.Opens} (b : D ≤ g ⁻¹ᵁ A) (j : Fin (d.N+1)) :
    ((Scheme.Modules.pullback g).obj (d.curveLine f)).res (le_top : D ≤ ⊤)
        (d.seedAlong f g j) =
      (g.appLE A D b).hom (P.coeffs f a (P.patch.seedValues j)) •
        pullbackSectionsOn g (d.curveLine f) A D b ((d.curveLine f).res a (P.generator f)) := by
  rw [seedAlong,top_restrict _ _ g b,P.base_coordinate f a,pullbackSectionsOn_smul_native]

end Param
end Data

end
end RationalCurves.Cone
