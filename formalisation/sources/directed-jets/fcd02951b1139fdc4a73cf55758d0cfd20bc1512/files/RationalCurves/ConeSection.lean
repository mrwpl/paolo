import RationalCurves.ConeCoordinates
import MiyaokaMori.Paper.S2WeightedJets.Cone.SeedSectionEquationsVanish
import MiyaokaMori.Paper.S2WeightedJets.Cone.SeedSectionInPunctured
import MiyaokaMori.Paper.S2WeightedJets.Cone.SeedSectionToProduct

/-! The actual twisted cone over X and its tautological nonzero section. -/

open AlgebraicGeometry CategoryTheory
open CategoryTheory.Limits
universe u
namespace RationalCurves.Cone
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  {N δ : ℕ} {e : ProjectiveEmbedding K X N} (E : EmbeddingEquations K e δ)

abbrev Z := twistedAffineCone (M e) N E.deg E.F E.homogeneous

abbrev puncture : (Z E).left.Opens :=
  puncturedCone (M e) N E.deg E.deg_pos E.F E.homogeneous

abbrev punctured := (puncture E).toScheme

def τ : punctured E ⟶ pullback (overField K X) (overField K X) :=
  puncturedConeToProduct e E (M e) E.deg_pos

def π₁ : punctured E ⟶ X := τ E ≫ pullback.fst _ _
def π₂ : punctured E ⟶ X := τ E ≫ pullback.snd _ _

theorem over_X : π₁ E = (puncture E).ι ≫ (Z E).hom := by
  unfold π₁ τ puncturedConeToProduct
  rw [pullback.lift_fst]
  rfl

theorem equations_at_section (j : E.ι) :
    evalHomogeneousAtSections (M e) (E.F j) (E.homogeneous j) (coordinate e) = 0 :=
  seedSection_equations_vanish e E (𝟙 X) _ (coordinates_projectivize e) j

def tuple : X ⟶ (Z E).left :=
  (seedSection (M e) N (coordinate e) E.deg E.F E.homogeneous (equations_at_section E)).1

theorem lift_tuple : ∃ s : X ⟶ punctured E, s ≫ (puncture E).ι = tuple E :=
  seedSection_mem_punctured e E (𝟙 X) _ (coordinates_projectivize e)
    E.deg_pos (equations_at_section E)

def seed : X ⟶ punctured E := (lift_tuple E).choose

theorem seed_tuple : seed E ≫ (puncture E).ι = tuple E := (lift_tuple E).choose_spec

theorem seed_diagonal :
    seed E ≫ τ E = pullback.lift (𝟙 X) (𝟙 X) (by simp) :=
  seedSection_comp_puncturedConeToProduct e E E.deg_pos (𝟙 X) _ (coordinates_projectivize e)
    (equations_at_section E) (seed E) (seed_tuple E)

@[simp] theorem seed_left : seed E ≫ π₁ E = 𝟙 X := by
  rw [π₁, ← Category.assoc, seed_diagonal, pullback.lift_fst]

@[simp] theorem seed_right : seed E ≫ π₂ E = 𝟙 X := by
  rw [π₂, ← Category.assoc, seed_diagonal, pullback.lift_snd]

theorem seed_preimage (U : X.Opens) : (seed E) ⁻¹ᵁ (π₂ E ⁻¹ᵁ U) = U := by
  rw [← Scheme.Hom.comp_preimage, seed_right]
  rfl

end
end RationalCurves.Cone
