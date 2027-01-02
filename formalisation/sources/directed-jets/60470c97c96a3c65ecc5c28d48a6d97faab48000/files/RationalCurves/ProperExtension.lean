import RationalCurves.ProperStalk
import RationalCurves.ConstantMapDegree
import MiyaokaMori.AlgebraicGeometry.Morphisms.PartialMapExtendOfDomainTop
import MiyaokaMori.AlgebraicGeometry.Varieties.Curves.ProjectiveLineStalkDvr

/-! Proper extension across all missing points on the parameter line. -/
open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry
universe u
namespace RationalCurves.Extension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option maxRecDepth 3200


variable {K : Type u} [Field K] {Y : Scheme.{u}} [Y.Over (Spec (CommRingCat.of K))]
    [IsProper (Y ↘ Spec (CommRingCat.of K))]

theorem full_domain (G : (ProjectiveLine K).PartialMap Y)
    (hg : G.hom ≫ Y ↘ Spec (CommRingCat.of K) =
      G.domain.ι ≫ ProjectiveLine K ↘ Spec (CommRingCat.of K)) :
    G.toRationalMap.domain = ⊤ := by
  letI : IsIntegral (ProjectiveLine K) := (ProjectiveLine.asSmoothProjectiveCurve K).isIntegral
  apply top_unique
  intro x _
  by_cases hx : x = genericPoint (ProjectiveLine K)
  · apply G.le_domain_toRationalMap
    rw [hx]
    exact (genericPoint_specializes _).mem_open G.domain.2 G.dense_domain.nonempty.choose_spec
  have hc := CurveDegree.closed_off_generic (ProjectiveLine.asSmoothProjectiveCurve K).dim_one hx
  obtain ⟨_,hd⟩ := ProjectiveLine.stalk_isDiscreteValuationRing x hc
  exact at_stalk G hg x

theorem extends_from_open {U : Scheme.{u}} [Nonempty U]
    (i : U ⟶ ProjectiveLine K) [IsOpenImmersion i] (g : U ⟶ Y)
    (hg : g ≫ Y ↘ Spec (CommRingCat.of K) = i ≫ ProjectiveLine K ↘ Spec (CommRingCat.of K)) :
    ∃ φ : ProjectiveLine K ⟶ Y, i ≫ φ = g ∧
      φ ≫ Y ↘ Spec (CommRingCat.of K) = ProjectiveLine K ↘ Spec (CommRingCat.of K) := by
  letI : IsIntegral (ProjectiveLine K) := (ProjectiveLine.asSmoothProjectiveCurve K).isIntegral
  have hd : Dense (i.opensRange : Set (ProjectiveLine K)) :=
    i.opensRange.isOpen.dense (Set.range_nonempty i)
  let G : (ProjectiveLine K).PartialMap Y :=
    ⟨i.opensRange,hd,i.isoOpensRange.inv ≫ g⟩
  have he : G.hom ≫ Y ↘ Spec (CommRingCat.of K) =
      G.domain.ι ≫ ProjectiveLine K ↘ Spec (CommRingCat.of K) := by
    dsimp only [G]
    rw [Category.assoc,hg,Scheme.Hom.isoOpensRange_inv_comp_assoc]
  have : Y.IsSeparated := by
    rw [Scheme.isSeparated_iff,← Limits.terminal.comp_from (Y ↘ Spec (CommRingCat.of K))]
    infer_instance
  obtain ⟨φ,hφ⟩ := G.exists_extension_of_domain_eq_top (full_domain G he)
  have : IsDominant G.domain.ι := Opens.isDominant_ι G.dense_domain
  refine ⟨φ,?_,ext_of_isDominant G.domain.ι ?_⟩
  · rw [← i.isoOpensRange_hom_ι,Category.assoc]
    exact (congrArg (i.isoOpensRange.hom ≫ ·) hφ).trans (i.isoOpensRange.hom_inv_id_assoc g)
  · rw [← Category.assoc,hφ,he]

end
end RationalCurves.Extension
