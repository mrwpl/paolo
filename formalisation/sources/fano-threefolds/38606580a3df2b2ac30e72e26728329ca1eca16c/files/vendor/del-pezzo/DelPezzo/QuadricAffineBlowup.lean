import StacksFrontier.AlgebraicGeometry.Blowup.AffineBlowUpComparison
import StacksFrontier.AlgebraicGeometry.Blowup.ProjectiveLineExceptional
import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.CoefficientBaseChangeCartesian
import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.ComparisonNatural
import StacksFrontier.RingTheory.MvPolynomial.VariablesRegular

open CategoryTheory AlgebraicGeometry MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.AlmostBlowUp
open Stacks.ProjectiveCohomology (projToSpecCoeff_eq_projModelToSpec projModelMap
  projModelMap_comp_projModelToSpec toSpecZero_comp_Spec_map_ofHom_algebraMap)

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace DelPezzo.QuadricAffine

noncomputable section

variable (k : Type u) [CommRing k]

/-- The coefficient ring of all three affine origin blowups in the incidence atlas. -/
abbrev R := MvPolynomial (Fin 2) k

/-- The ideal sheaf of the coordinate origin on the affine plane. -/
abbrev center : (Spec (.of (R k))).IdealSheafData :=
  centerIdealSheaf (R k) (X 0) (X 1)

/-- The grading by direction degree on k[u,v][T₀,T₁]/(vT₀-uT₁). -/
abbrev grading := modificationGrading (R k) (X 0) (X 1)

instance : GradedRing (grading k) :=
  (twoGeneratorSquare (R k) (X 0) (X 1)).modificationGraded

abbrev model : Scheme.{u} := AlgebraicGeometry.Proj (grading k)

theorem coordinatePair_regular :
    RingTheory.Sequence.IsWeaklyRegular (R k) [(X 0 : R k), X 1] := by
  simpa [List.ofFn_succ] using MvPolynomial.isWeaklyRegular_ofFn_X (R := k) 1

private def affineOver :
    Over.mk (Stacks.Blowup.toSpec (centerIdeal (R k) (X 0) (X 1))) ≅
      Over.mk (blowUpToBase (center k)) :=
  (Stacks.Blowup.nonempty_over_iso_blowUpToBase (R k) (centerIdeal (R k) (X 0) (X 1))).some

/-- The ideal-sheaf blowup of the origin is the determinant hypersurface. -/
def blowupIsoModel : blowUp (center k) ≅ model k :=
  (Over.forget _).mapIso (affineOver k).symm ≪≫
    blowUpSpecIsoModification (R k) (X 0) (X 1) (coordinatePair_regular k)

@[reassoc] theorem blowupIsoModel_hom_toBase :
    (blowupIsoModel k).hom ≫ modificationToBase (R k) (X 0) (X 1) = blowUpToBase (center k) := by
  change ((affineOver k).inv.left ≫ blowUpSpecToModification (R k) (X 0) (X 1)) ≫ _ = _
  rw [Category.assoc, blowUpSpecToModification_comp_modificationToBase]
  exact Over.w (affineOver k).inv

@[reassoc] theorem blowupIsoModel_inv_toBase :
    (blowupIsoModel k).inv ≫ blowUpToBase (center k) = modificationToBase (R k) (X 0) (X 1) := by
  rw [← blowupIsoModel_hom_toBase, Iso.inv_hom_id_assoc]

/-- The quotient presentation as a graded map from the homogeneous ring of the projective line. -/
def quotientGraded : polyGrading (R k) 1 →+*ᵍ grading k where
  __ := Ideal.Quotient.mk (relationIdeal (R k) (X 0) (X 1))
  map_mem {_ x} h := AddSubgroup.mem_map_of_mem _ ((Submodule.mem_toAddSubgroup _).mpr h)

theorem quotientGraded_surjective : Function.Surjective (quotientGraded k) :=
  show Function.Surjective (Ideal.Quotient.mk (relationIdeal (R k) (X 0) (X 1))) from
    Ideal.Quotient.mk_surjective

/-- The incidence embedding in the projective line over the affine plane. -/
def modelEmbedding : model k ⟶ AlgebraicGeometry.Proj (polyGrading (R k) 1) :=
  Proj.map (quotientGraded k) (Proj.irrelevant_le_map_of_surjective _ (quotientGraded_surjective k))

instance : IsClosedImmersion (modelEmbedding k) :=
  Proj.isClosedImmersion_map_of_surjective _ (quotientGraded_surjective k)

@[reassoc] theorem modelEmbedding_toBase :
    modelEmbedding k ≫ projToSpecCoeff (R k) 1 = modificationToBase (R k) (X 0) (X 1) := by
  have hz : (quotientGraded k).gradedZeroRingHom.comp
      (algebraMap (R k) (polyGrading (R k) 1 0)) = baseRingHom (R k) (X 0) (X 1) := by
    apply RingHom.ext
    intro a
    exact Subtype.ext rfl
  rw [projToSpecCoeff_eq_projModelToSpec, ← toSpecZero_comp_Spec_map_ofHom_algebraMap,
    modelEmbedding, Proj.map_toSpecZero_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hz] <;> rfl

/-- The projective direction [T₀:T₁], over the original coefficient ring. -/
def modelDirection : model k ⟶ AlgebraicGeometry.Proj (polyGrading k 1) :=
  modelEmbedding k ≫ projModelMap 1 (algebraMap k (R k))

/-- The direction map on the actual ideal-sheaf blowup. -/
def direction : blowUp (center k) ⟶ AlgebraicGeometry.Proj (polyGrading k 1) :=
  (blowupIsoModel k).hom ≫ modelDirection k

@[reassoc] theorem direction_toBase :
    direction k ≫ projToSpecCoeff k 1 =
      blowUpToBase (center k) ≫ Spec.map (CommRingCat.ofHom (algebraMap k (R k))) := by
  rw [direction, modelDirection, Category.assoc, Category.assoc,
    projToSpecCoeff_eq_projModelToSpec, projModelMap_comp_projModelToSpec,
    ← projToSpecCoeff_eq_projModelToSpec, modelEmbedding_toBase_assoc, blowupIsoModel_hom_toBase_assoc]

end

end DelPezzo.QuadricAffine
