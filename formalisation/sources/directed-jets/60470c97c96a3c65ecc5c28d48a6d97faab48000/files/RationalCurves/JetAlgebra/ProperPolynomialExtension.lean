import RationalCurves.ProperStalk
import RationalCurves.ParameterChart
import MiyaokaMori.AlgebraicGeometry.Divisors.Cartier.CartierFiniteSupport
import MiyaokaMori.AlgebraicGeometry.Morphisms.PartialMapExtendOfDomainTop
import MiyaokaMori.AlgebraicGeometry.Varieties.Curves.ProjectiveLineStalkDvr

/-! Proper extension with only curve topology and valuative support.
Adapt the elementary arguments of ConstantMapDegree.closed_off_generic,
ProperExtension and ExtendParameter, avoiding their unrelated positivity
imports. The valuative criterion and the actual DVR stalks of P1 are used. -/

open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3200

theorem curve_closed_off_generic {C : Scheme.{u}} [IsIntegral C]
    (hc : topologicalKrullDim C = 1) {x : C} (hx : x ≠ genericPoint C) :
    IsClosed ({x} : Set C) := by
  apply AlgebraicGeometry.Intersection.isClosed_singleton_of_coheight_eq_one hc.le x
  let _ : PartialOrder C := specializationOrder C
  have hdim : Order.krullDim C = 1 := by
    rw [← Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := C))]
    exact hc
  have hlt : x < genericPoint C := lt_of_le_of_ne
    (Scheme.le_iff_specializes.mpr (genericPoint_specializes x)) hx
  exact le_antisymm (WithBot.coe_le_coe.mp ((Order.coheight_le_krullDim x).trans hdim.le))
    (le_trans le_add_self (Order.coheight_add_one_le hlt))

variable {K : Type u} [Field K] {Y : Scheme.{u}} [Y.Over (Spec (CommRingCat.of K))]
  [IsProper (Y ↘ Spec (CommRingCat.of K))]

theorem proper_full_domain (G : (ProjectiveLine K).PartialMap Y)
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
  have hc := curve_closed_off_generic (ProjectiveLine.asSmoothProjectiveCurve K).dim_one hx
  obtain ⟨_,hd⟩ := ProjectiveLine.stalk_isDiscreteValuationRing x hc
  exact RationalCurves.Extension.at_stalk G hg x

theorem proper_extends_from_open {U : Scheme.{u}} [Nonempty U]
    (i : U ⟶ ProjectiveLine K) [IsOpenImmersion i] (g : U ⟶ Y)
    (hg : g ≫ Y ↘ Spec (CommRingCat.of K) = i ≫ ProjectiveLine K ↘ Spec (CommRingCat.of K)) :
    ∃ φ : ProjectiveLine K ⟶ Y, i ≫ φ = g ∧
      φ ≫ Y ↘ Spec (CommRingCat.of K) = ProjectiveLine K ↘ Spec (CommRingCat.of K) := by
  letI : IsIntegral (ProjectiveLine K) := (ProjectiveLine.asSmoothProjectiveCurve K).isIntegral
  have hd : Dense (i.opensRange : Set (ProjectiveLine K)) :=
    i.opensRange.isOpen.dense (Set.range_nonempty i)
  let G : (ProjectiveLine K).PartialMap Y := ⟨i.opensRange,hd,i.isoOpensRange.inv ≫ g⟩
  have he : G.hom ≫ Y ↘ Spec (CommRingCat.of K) =
      G.domain.ι ≫ ProjectiveLine K ↘ Spec (CommRingCat.of K) := by
    dsimp only [G]
    rw [Category.assoc,hg,Scheme.Hom.isoOpensRange_inv_comp_assoc]
  letI : Y.IsSeparated := by
    rw [Scheme.isSeparated_iff,← Limits.terminal.comp_from (Y ↘ Spec (CommRingCat.of K))]
    infer_instance
  obtain ⟨φ,hφ⟩ := G.exists_extension_of_domain_eq_top (proper_full_domain G he)
  letI : IsDominant G.domain.ι := Opens.isDominant_ι G.dense_domain
  refine ⟨φ,?_,ext_of_isDominant G.domain.ι ?_⟩
  · rw [← i.isoOpensRange_hom_ι,Category.assoc]
    exact (congrArg (i.isoOpensRange.hom ≫ ·) hφ).trans (i.isoOpensRange.hom_inv_id_assoc g)
  · rw [← Category.assoc,hφ,he]

theorem proper_polynomial_parameter (p : Polynomial K) (hp : p ≠ 0)
    (g : Extension.patch p ⟶ Y)
    (hg : g ≫ Y ↘ Spec (CommRingCat.of K) = Spec.map (CommRingCat.ofHom (Extension.scalars p))) :
    ∃ φ : ProjectiveLine K ⟶ Y, Extension.inclusion p ≫ φ = g ∧
      φ ≫ Y ↘ Spec (CommRingCat.of K) = ProjectiveLine K ↘ Spec (CommRingCat.of K) := by
  letI : IsDomain (Localization.Away p) := Localization.Away.isDomain hp
  letI : Nonempty (Extension.patch p) :=
    inferInstanceAs (Nonempty (PrimeSpectrum (Localization.Away p)))
  exact proper_extends_from_open (Extension.inclusion p) g
    (hg.trans (Extension.inclusion_over p).symm)

end
end RationalCurves.JetAlgebra
