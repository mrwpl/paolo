import FanoThreefolds

#print axioms FanoThreefolds.PanelE.PointProjAtlas.completeBase_affine_le_iff
#print axioms FanoThreefolds.PanelE.PointProjAtlas.dual_values_mem_iff
#print axioms FanoThreefolds.PanelE.PointProjAtlas.stalk_le_power_iff_chart
#print axioms FanoThreefolds.PanelE.PointProjAtlas.comap_map_chart
#print axioms FanoThreefolds.PanelE.PointProjAtlas.exists_extended_mark
#print axioms FanoThreefolds.PanelE.PointProjAtlas.marked_chart_power_iff
#print axioms FanoThreefolds.PanelE.PointProjAtlas.onDual_values_ideal_iff
#print axioms FanoThreefolds.PanelE.PointProjAtlas.canonicalBase_affine_le_iff
#print axioms FanoThreefolds.PanelE.PointProjAtlas.complete_values_ideal_iff
#print axioms FanoThreefolds.PanelE.PointProjAtlas.completeAffineEvaluation
#print axioms FanoThreefolds.PanelE.PointProjAtlas.completeAffineEvaluation_eq_field
#print axioms FanoThreefolds.PanelE.PointProjAtlas.completeAffineEvaluation_apply
#print axioms FanoThreefolds.PanelE.PointProjAtlas.completeAffineBase_le_iff
#print axioms FanoThreefolds.PanelE.PointProjAtlas.completeAffineEvaluation_one_of_restriction
#print axioms FanoThreefolds.PanelE.PointProjAtlas.completeAffineIdeal_map_of_restriction
#print axioms FanoThreefolds.PanelE.PointProjAtlas.completeBaseIdeal_chart_extension
#print axioms FanoThreefolds.PanelE.PointProjAtlas.exists_marked_point_stalk_powers_of_chart
#print axioms FanoThreefolds.PanelE.PointProjAtlas.atlasStructure_locallyOfFiniteType
#print axioms FanoThreefolds.PanelE.PointProjAtlas.completeBase_marked_stalk_powers
#print axioms FanoThreefolds.PanelE.pointBase_dimension_of_mapped_chart_ideal
#print axioms FanoThreefolds.PanelE.pointBase_dimension_of_mapped_chart_ideals
#print axioms FanoThreefolds.PanelE.pointBase_sections_nontrivial_of_scalar_extension
#print axioms FanoThreefolds.PanelE.PointProjAtlas.atlasAffineChart
#print axioms FanoThreefolds.PanelE.PointProjAtlas.atlasIdeal_dimension_of_chart_extension
#print axioms FanoThreefolds.PanelE.PointProjAtlas.completeBase_dimension_coefficientExtension
#print axioms FanoThreefolds.PanelE.PointProjAtlas.completeAnticanonical_nontrivial_coefficientExtension
#print axioms FanoThreefolds.PanelE.PointProjAtlas.extended_chart_evaluation_ext
#print axioms FanoThreefolds.PanelE.PointProjAtlas.completeBase_original_mark_descends
#print axioms FanoThreefolds.PanelE.PointProjAtlas.exists_mark_between_coefficient_extensions

open CategoryTheory AlgebraicGeometry FanoThreefolds FanoThreefolds.PanelE
open FanoThreefolds.PanelE.PointProjAtlas
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open Stacks.ProjectiveChart (isAffineOpen_subschemeChart)

universe u v w

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra chartAlgebra

section
variable {k : Type u} [Field k] {n m : ℕ}
  (d : Fin m → ℕ) (F : (b : Fin m) → polyGrading k n (d b))
  (K : Type v) [Field K] [Algebra k K]

#check @completeBase_dimension_coefficientExtension
#check @completeAnticanonical_nontrivial_coefficientExtension
#check @exists_mark_between_coefficient_extensions

example [Stacks.Ample.IsInvertibleModule _ (canonicalBundle (atlasStructure d F))]
    [Stacks.Ample.IsInvertibleModule _ (sheafDual (canonicalBundle (atlasStructure d F)))]
    [Stacks.Ample.IsInvertibleModule _ (canonicalBundle (atlasStructure d (extendForms d F (algebraMap k K))))]
    [Stacks.Ample.IsInvertibleModule _ (sheafDual (canonicalBundle (atlasStructure d (extendForms d F (algebraMap k K)))))] :
    topologicalKrullDim (fixedCompleteBaseIdeal (sheafDual (canonicalBundle (atlasStructure d F)))).subscheme =
      topologicalKrullDim (fixedCompleteBaseIdeal
        (sheafDual (canonicalBundle (atlasStructure d (extendForms d F (algebraMap k K)))))).subscheme :=
  completeBase_dimension_coefficientExtension d F K

example : Nontrivial Γ(sheafDual (canonicalBundle (atlasStructure d F)), ⊤) ↔
    Nontrivial Γ(sheafDual (canonicalBundle (atlasStructure d (extendForms d F (algebraMap k K)))), ⊤) :=
  completeAnticanonical_nontrivial_coefficientExtension d F K

example (L : Type w) [Field L] [Algebra k L] (i : Fin (n+1)) (coords : Fin n → k)
    [Stacks.Ample.IsInvertibleModule _ (canonicalBundle (atlasStructure d F))]
    [Stacks.Ample.IsInvertibleModule _ (atlasAnticanonical d F)]
    [Stacks.Ample.IsInvertibleModule _ (canonicalBundle (atlasStructure d (extendForms d F (algebraMap k K))))]
    [Stacks.Ample.IsInvertibleModule _ (atlasAnticanonical d (extendForms d F (algebraMap k K)))]
    [Stacks.Ample.IsInvertibleModule _ (canonicalBundle (atlasStructure d (extendForms d F (algebraMap k L))))]
    [Stacks.Ample.IsInvertibleModule _ (atlasAnticanonical d (extendForms d F (algebraMap k L)))]
    (x : atlasScheme d (extendForms d F (algebraMap k K)))
    (hx : x ∈ atlasOpen d (extendForms d F (algebraMap k K)) i)
    (ev : chartSections d (extendForms d F (algebraMap k K)) i →ₐ[K] K)
    (mark : RingHom.ker ev = ((isAffineOpen_subschemeChart
       (atlasInclusion d (extendForms d F (algebraMap k K))) i).primeIdealOf ⟨x,hx⟩).asIdeal)
    (values : ∀ p, ev (sourcePresentation d (extendForms d F (algebraMap k K)) i p) =
      MvPolynomial.aeval ((algebraMap k K) ∘ coords) p) :
    ∃ y : atlasScheme d (extendForms d F (algebraMap k L)), IsClosed ({y} : Set _) ∧
      (AlgebraicGeometry.IdealSheafData.stalk (fixedCompleteBaseIdeal
        (sheafDual (canonicalBundle (atlasStructure d (extendForms d F (algebraMap k L)))))) y ≤
          IsLocalRing.maximalIdeal ((atlasScheme d (extendForms d F (algebraMap k L))).presheaf.stalk y) ^ 2 ↔
       AlgebraicGeometry.IdealSheafData.stalk (fixedCompleteBaseIdeal
        (sheafDual (canonicalBundle (atlasStructure d (extendForms d F (algebraMap k K)))))) x ≤
          IsLocalRing.maximalIdeal ((atlasScheme d (extendForms d F (algebraMap k K))).presheaf.stalk x) ^ 2) := by
  obtain ⟨y, _, _, closed, _, _, order⟩ :=
    exists_mark_between_coefficient_extensions d F K L i coords x hx ev mark values
  exact ⟨y, closed, order 2⟩
end
