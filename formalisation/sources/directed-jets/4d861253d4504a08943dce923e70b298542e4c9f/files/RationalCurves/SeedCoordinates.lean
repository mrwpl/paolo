import RationalCurves.SeedPullCoordinates
import MiyaokaMori.AlgebraicGeometry.Modules.Pullback.ConeMorphismScaleOfCoordinatesHelpers

/-! Centre of the jet coordinates in the original ample line.
Evaluate at the universal point of the base affine and use
injectivity of the vector correspondence in its chosen frame. -/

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
  {N δ : ℕ} {e : ProjectiveEmbedding K X N} (E : EmbeddingEquations K e δ)

theorem seed_tot :
    seed E ≫ embed E = (seedSection.totSection (M e) N (coordinate e)).1 := by
  rw [embed,← Category.assoc,seed_tuple]
  unfold tuple seedSection
  exact IsClosedImmersion.lift_fac _ _ _

open AffinePoint
namespace Data.Chart
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] {d : Data i} {n r k : ℕ}
variable (P : d.Chart n r)

def initial (j : Fin (d.N+1)) :=
  P.frame.coord le_rfl ((M d.e).res le_top (coordinate d.e j))

theorem initial_eq : P.initial = P.seedValues := by
  let α := RingHom.id Γ(X,P.c.base)
  apply vector_inj (M d.e) P.c.baseAffine P.generator α P.frame
  let m : Over.mk (𝟙 X) ⟶ tot (M d.e) d.N :=
    Over.homMk _ (seedSection.totSection (M d.e) d.N (coordinate d.e)).2
  have eq : (point P.c.baseAffine α ≫ seed d.equations) ≫ embed d.equations =
      (vector (M d.e) P.c.baseAffine P.generator α P.initial).left := by
    rw [Category.assoc,seed_tot]
    refine vector_pull (M d.e) P.c.baseAffine P.generator α P.initial
      (point P.c.baseAffine α) (Category.comp_id _) m (V := P.c.base)
      le_rfl (lands _ _) P.initial (fun j => ?_) (fun j => (toGlobal_point _ α _).symm)
    have a : entry (M d.e) (𝟙 X) m j = sectionPullbackAlong (𝟙 X) (coordinate d.e j) :=
      (seedSection.totSection_coordinate (M d.e) d.N (coordinate d.e) j m rfl).trans
        (id_transfer _ _)
    have b : (M d.e).res (le_top : P.c.base ≤ ⊤) (coordinate d.e j) =
        P.initial j • P.generator := by
      have t := P.frame.coord_smul_frame le_rfl ((M d.e).res le_top (coordinate d.e j))
      rw [res_self] at t
      exact t.symm
    rw [a,top_restrict _ _ (𝟙 X) (U := P.c.base) (A := P.c.base) le_rfl,b,pullbackSectionsOn_smul_native]
    have u : (Scheme.Hom.appLE (𝟙 X) P.c.base P.c.base le_rfl).hom (P.initial j) = P.initial j := by
      simp [Scheme.Hom.appLE]
      exact ConcreteCategory.congr_hom (X.presheaf.map_id (Opposite.op P.c.base)) (P.initial j)
    rw [u]
  exact eq.symm.trans (P.seed_vector α)

theorem initial_section (j : Fin (d.N+1)) :
    (M d.e).res (le_top : P.c.base ≤ ⊤) (coordinate d.e j) =
      P.seedValues j • P.generator := by
  rw [← P.initial_eq]
  have h := P.frame.coord_smul_frame le_rfl ((M d.e).res le_top (coordinate d.e j))
  rw [res_self] at h
  exact h.symm

end Data.Chart

end
end RationalCurves.Cone
