import RationalCurves.GlobalForms
import MiyaokaMori.AlgebraicGeometry.Morphisms.ProjectiveOverField
import MiyaokaMori.Paper.S2WeightedJets.Cone.HomogeneousIdealGenerators

/-! Projective data from the intrinsic assumptions, using the same equations
in the high-twist argument and in the construction of the twisted cone. -/

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.Cone
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]

abbrev overField (K : Type u) [Field K] (X : Scheme.{u}) [X.Over (Spec (CommRingCat.of K))] :=
  X ↘ Spec (CommRingCat.of K)

structure Data {V : X.Modules} (ι : V ⟶ dualSheaf (Omega (overField K X))) where
  N : ℕ
  e : ProjectiveEmbedding K X N
  system : Projective.BoundedSystem (overField K X) e.emb e.over ι

variable {V : X.Modules} {ι : V ⟶ dualSheaf (Omega (overField K X))}

theorem data_exists [Nonempty X] [V.IsCoherent] (hX : IsProjectiveOver K X)
    (ι : V ⟶ dualSheaf (Omega (overField K X))) : Nonempty (Data ι) := by
  obtain ⟨N,j,hc,ho⟩ := hX
  let e : ProjectiveEmbedding K X N := @ProjectiveEmbedding.mk K _ X _ N j hc ho.comp_over
  obtain ⟨B⟩ := Projective.bounded_system (overField K X) e.emb e.over ι
  exact ⟨N,e,B⟩

def Data.equations (d : Data ι) : EmbeddingEquations K d.e d.system.δ where
  ι := d.system.equations.indices
  deg := d.system.equations.deg
  F := d.system.equations.poly
  homogeneous := d.system.equations.homogeneous d.e.emb
  deg_le := d.system.bounded
  deg_pos := d.system.equations.pos
  δ_pos := d.system.pos
  spans := d.system.equations.generates

instance (d : Data ι) : Fintype d.equations.ι := d.system.equations.finite

instance hyperplane_lineBundle {N : ℕ} (e : ProjectiveEmbedding K X N) :
    (e.oX 1).IsLineBundle := by
  unfold ProjectiveEmbedding.oX
  infer_instance

theorem Data.hyperplane_ample (d : Data ι) : IsAmple (d.e.oX 1) :=
  IsAmple.pullback_of_isClosedImmersion d.e.emb _ (projectiveSpaceTwist_one_isAmple K d.N)

end
end RationalCurves.Cone
