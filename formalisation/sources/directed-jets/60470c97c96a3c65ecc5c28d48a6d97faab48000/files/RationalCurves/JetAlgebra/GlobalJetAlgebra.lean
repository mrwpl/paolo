import RationalCurves.JetAlgebra.FullJetPieces
import MiyaokaMori.AlgebraicGeometry.Proj.ProjectiveSpace.TwistedAffineConeAffineHom
import MiyaokaMori.Paper.S2WeightedJets.Jets.JetGradedAlgebraSectionsBridge

/-! The actual global graded coordinate algebra in the manuscript.

We take the closed twisted cone over X, base change it along f, and take
jets based at its pulled-back tautological section. The pinned relative
jet construction supplies the quasi-coherent graded algebra (multiplication
included), with its actual affine based-jet-algebra descriptions. These
lower-level constructions use rescaling and descent, not a bend-and-break
endpoint. Comparison of its weight sheaves with `fullJetPiece`, and the
global high/radial ideal calculations, remain separate obligations.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)

theorem fullCone_tuple_over :
    Cone.tuple (fullJetData X).equations ≫ (Cone.Z (fullJetData X).equations).hom =
      𝟙 X.toScheme := by
  rw [← Cone.seed_tuple, Category.assoc, ← Cone.over_X, Cone.seed_left]

variable (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)

def fullTwistedCone : Over C.toScheme :=
  Over.mk (pullback.snd (Cone.Z (fullJetData X).equations).hom f)

instance fullTwistedCone_affine : IsAffineHom (fullTwistedCone X C f).hom := by
  dsimp only [fullTwistedCone, Over.mk_hom]
  exact MorphismProperty.pullback_snd _ _ inferInstance

def fullConeSection : C.toScheme ⟶ (fullTwistedCone X C f).left :=
  pullback.lift (f ≫ Cone.tuple (fullJetData X).equations) (𝟙 C.toScheme)
    (by rw [Category.assoc, fullCone_tuple_over]; simp)

theorem fullConeSection_over : fullConeSection X C f ≫ (fullTwistedCone X C f).hom =
    𝟙 C.toScheme := pullback.lift_snd _ _ _

def fullJetAlgebra (k : ℕ) : C.toScheme.GradedQCAlgebra :=
  (jetGradedAlgebra (k := K) (fullTwistedCone X C f) (fullConeSection X C f)
    (fullConeSection_over X C f) k).1

def fullAffineJetAlgebra (k : ℕ) : C.toScheme.GradedAffineAlgebra :=
  jetGradedAffineAlgebra (fullTwistedCone X C f) (fullConeSection X C f)
    (fullConeSection_over X C f) k

theorem fullAffineJetAlgebra_connected (k : ℕ) :
    (fullAffineJetAlgebra X C f k).IsConnected :=
  jetGradedAffineAlgebra_isConnected _ _ _ _

/-- The global multiplication and grading agree with the actual based-jet
coordinate rings on each affine chart, preserving the structure scalars. -/
theorem fullJetAlgebra_affine_coordinates (k : ℕ) (U : C.toScheme.AffineZariskiSite) :
    ∃ e : (fullJetAlgebra X C f k).toGradedAffineAlgebra.toAffineAlgebra.sections U ≃+*
        (fullAffineJetAlgebra X C f k).toAffineAlgebra.sections U,
      (∀ m a, a ∈ (fullJetAlgebra X C f k).toGradedAffineAlgebra.grading U m ↔
        e a ∈ (fullAffineJetAlgebra X C f k).grading U m) ∧
      (∀ a : Γ(C.toScheme,U.toOpens),
        e ((fullJetAlgebra X C f k).toGradedAffineAlgebra.toAffineAlgebra.unitHom U a) =
          (fullAffineJetAlgebra X C f k).toAffineAlgebra.unitHom U a) :=
  jetGradedAlgebra_sections_equiv_jetGradedAffineAlgebra _ _ _ _ U

end
end RationalCurves.JetAlgebra
