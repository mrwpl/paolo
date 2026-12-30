import RationalCurves.EveryPoint.StalkEvaluation
import RationalCurves.EveryPoint.GenericExtension
import MiyaokaMori.AlgebraicGeometry.Varieties.Dimension.Stacks0a216

/-! On the base curve the local parameter is nonconstant in the
field of transcendence degree one. Its pullback remains a nonzero
nonunit at every point of the fibre. -/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Intersection
open scoped AlgebraicGeometry
universe u
namespace RationalCurves
open Cone
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4600

namespace EveryPoint
open Data.Chart
variable {K : Type u} [Field K] (B : SmoothProjectiveCurve K)

theorem field_trdeg (Y : Scheme.{u}) [IsIntegral Y] [Y.Over (Spec (CommRingCat.of K))]
    [IsProper (overField K Y)] (hy : topologicalKrullDim Y = 1) :
    letI := (constantsAt K Y).toAlgebra
    Algebra.trdeg K Y.functionField = 1 := by
  let κ := ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ (overField K Y).appTop ≫
    Y.presheaf.germ ⊤ (genericPoint Y) trivial).hom
  have he : constantsAt K Y = κ := by
    have h : (overField K Y).appLE ⊤ ⊤ le_top =
        (overField K Y).app ⊤ := Scheme.Hom.appLE_eq_app _
    unfold constantsAt fieldOn
    rw [h]
    rfl
  rw [he]
  letI := κ.toAlgebra
  apply Cardinal.toENat_eq_one.mp
  have h := topologicalKrullDim_eq_trdeg_functionField (k := K) Y
  have heq : (↑(Cardinal.toENat (Algebra.trdeg K Y.functionField)) : WithBot ℕ∞) = 1 :=
    h.symm.trans hy
  exact WithBot.coe_eq_coe.mp (heq.trans WithBot.coe_one.symm)

theorem curve_trdeg :
    letI := (constantsAt K B.carrier).toAlgebra
    Algebra.trdeg K B.carrier.functionField = 1 := by
  have : IsProper (overField K B.carrier) := IsProjectiveOver.isProper B.projective
  exact field_trdeg (K := K) B.carrier B.dim_one

theorem local_parameter (x : B.carrier) (hx : IsClosed ({x} : Set B.carrier)) :
    ∃ z : B.carrier.presheaf.stalk x, Irreducible z ∧
      ∀ a : K, algebraMap (B.carrier.presheaf.stalk x) B.carrier.functionField z ≠
        constantsAt K B.carrier a := by
  haveI := B.isDiscreteValuationRing_stalk x (B.coheight_eq_one_of_isClosed x hx)
  obtain ⟨z,hz⟩ := IsDiscreteValuationRing.exists_irreducible (B.carrier.presheaf.stalk x)
  refine ⟨z,hz,fun a h => ?_⟩
  rw [← stalk_into_constants (K := K) x,RingHom.comp_apply] at h
  have h' := (IsFractionRing.injective _ B.carrier.functionField) h
  by_cases ha : a = 0
  · exact hz.ne_zero (by rw [h',ha,map_zero])
  · exact hz.not_isUnit (h'.symm ▸ ((isUnit_iff_ne_zero.mpr ha).map (stalkK K x)))

theorem base_parameter {S : Scheme.{u}} [IsIntegral S]
    (p : S ⟶ B.carrier) [IsDominant p] (x : S)
    (hx : IsClosed ({p x} : Set B.carrier)) :
    ∃ (z : B.carrier.functionField) (s : S.presheaf.stalk x),
      (∀ a : K, z ≠ constantsAt K B.carrier a) ∧
      Scheme.dominantFunctionFieldMap p z =
        algebraMap (S.presheaf.stalk x) S.functionField s ∧
      s ≠ 0 ∧ ¬ IsUnit s := by
  obtain ⟨z,hz,hn⟩ := local_parameter B _ hx
  refine ⟨_,p.stalkMap x z,hn,Scheme.dominantFunctionFieldMap_algebraMap p x z,?_,?_⟩
  · exact (map_ne_zero_iff (p.stalkMap x).hom (Scheme.dominant_stalkMap_injective p x)).mpr hz.ne_zero
  · exact fun h => hz.not_isUnit (isUnit_of_map_unit (p.stalkMap x).hom z h)

end EveryPoint
end
end RationalCurves
