import FanoThreefolds.NativeGenusSevenExistenceCoefficients
import FanoThreefolds.NativeGenusSevenExistenceRingEquations
import FanoThreefolds.ClaudeGenusEightExistenceUnit04
import StacksFrontier.AlgebraicGeometry.ProjCoherentCohomologyFinite.Basic

open AlgebraicGeometry CategoryTheory MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.ProjectiveCohomology (projModelMap)
universe u
namespace FanoThreefolds.PanelE.GenusSeven.Existence
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

def universalForm (k : Type u) [CommRing k] (i : Fin 7) : polyGrading (Coeff k) 15 1 :=
  coefficientRow (fun j : Fin 16 => (X (i,j) : Coeff k))

theorem map_universalForm (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K]
    (L : Fin 7 → Form K) (i : Fin 7) :
    MvPolynomial.map (specialize k L) (universalForm k i).val = (L i).val := by
  refine Eq.trans ?_ (linear_expand (L i))
  change MvPolynomial.map (specialize k L) (∑ j : Fin 16, C (X (i, j) : Coeff k) * X j) = _
  simp [specialize, map_sum]

/-- The actual projective family over the 112 coefficients. -/
def familyIdeal (k : Type u) [Field k] :
    (AlgebraicGeometry.Proj (polyGrading (Coeff k) 15)).IdealSheafData :=
  spinorOver (C : k →+* Coeff k) ⊔ ⨆ i : Fin 7, ringFormIdeal (Coeff k) 1 (universalForm k i)

abbrev project (k : Type u) [Field k] : (familyIdeal k).subscheme ⟶ Space k :=
  (familyIdeal k).subschemeι ≫ projToSpecCoeff (Coeff k) 15

theorem specialize_familyIdeal (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K]
    (L : Fin 7 → Form K) :
    (familyIdeal k).comap (projModelMap 15 (specialize k L)) = sectionIdeal L := by
  rw [familyIdeal, Scheme.IdealSheafData.comap_sup, spinorOver_comap, spinorOver_field,
    Claude20261209.GenusEight.Ring.comap_iSup, sectionIdeal]
  congr 1
  apply congrArg iSup
  funext i
  exact (comap_ringFormIdeal (specialize k L) _ _ (map_universalForm k L i)).trans
    (ringFormIdeal_field K 1 (L i))

/-- The frozen literal section ideal, including its scheme structure, is the
fibre of the universal incidence scheme along the specified coefficient morphism. -/
theorem fibre_cartesian (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K]
    (L : Fin 7 → Form K) :
    ∃ g : (sectionIdeal L).subscheme ⟶ (familyIdeal k).subscheme,
      IsPullback g ((sectionIdeal L).subschemeι ≫ projToSpecCoeff K 15)
        (project k) (coefficientPoint k L) := by
  obtain ⟨g, sq⟩ := Claude20261209.GenusEight.Ring.closed_square (familyIdeal k) _ _
    (specialize_familyIdeal k L)
  refine ⟨g, sq.paste_vert ?_⟩
  change IsPullback (projModelMap 15 (specialize k L)) (projToSpecCoeff K 15)
    (projToSpecCoeff (Coeff k) 15) (Spec.map (CommRingCat.ofHom (specialize k L)))
  rw [Stacks.ProjectiveCohomology.projToSpecCoeff_eq_projModelToSpec,
    Stacks.ProjectiveCohomology.projToSpecCoeff_eq_projModelToSpec]
  exact (Stacks.ProjectiveCohomology.isPullback_projModelToSpec (Coeff k) K 15 (specialize k L)).flip

instance project_proper (k : Type u) [Field k] : IsProper (project k) := by
  letI := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff (Coeff k) 15
  dsimp only [project]
  infer_instance

instance project_presentation (k : Type u) [Field k] : LocallyOfFinitePresentation (project k) := by
  letI : Smooth (projToSpecCoeff (Coeff k) 15) :=
    Stacks.AlgebraicGeometry.ProjPolyChart.smooth_projToSpecCoeff (Coeff k) 15
  letI : IsLocallyNoetherian (AlgebraicGeometry.Proj (polyGrading (Coeff k) 15)) :=
    LocallyOfFiniteType.isLocallyNoetherian (projToSpecCoeff (Coeff k) 15)
  dsimp only [project]
  infer_instance

end
end FanoThreefolds.PanelE.GenusSeven.Existence
