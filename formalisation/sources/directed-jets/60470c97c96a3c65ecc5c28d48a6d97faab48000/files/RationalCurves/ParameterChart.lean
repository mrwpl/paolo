import MiyaokaMori.AlgebraicGeometry.Proj.ProjectiveSpace.ProjectiveLineStdChartRange

/-! The standard chart of P¹ written in the one polynomial variable
of the jet and restricted away from one of the entries. -/
open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry
universe u
namespace RationalCurves.Extension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option maxRecDepth 3200


variable (K : Type u) [Field K]

abbrev Line := Spec (CommRingCat.of (Polynomial K))

def chart : Line K ⟶ ProjectiveLine K :=
  Spec.map (MvPolynomial.uniqueAlgEquiv K (ULift.{u} (Fin 1))).toRingEquiv.toCommRingCatIso.hom ≫
    (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (CommRingCat.of K)).inv ≫
      ProjectiveLine.stdChart K

instance : IsOpenImmersion (chart K) := by
  unfold chart
  infer_instance

theorem chart_over : chart K ≫ ProjectiveLine K ↘ Spec (CommRingCat.of K) =
    Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K)) := by
  change chart K ≫ ProjectiveSpace.toSpecBase 1 K = _
  rw [chart,Category.assoc,Category.assoc,ProjectiveLine.stdChart_comp_toSpecBase,
    Scheme.affineLineOver.toBase,AffineSpace.SpecIso_inv_over,← Spec.map_comp]
  apply congrArg Spec.map
  ext x : 2
  exact (MvPolynomial.uniqueAlgEquiv K (ULift.{u} (Fin 1))).commutes x

variable {K} (p : Polynomial K)
abbrev patch := Spec (CommRingCat.of (Localization.Away p))
abbrev onLine : patch p ⟶ Line K :=
  Spec.map (CommRingCat.ofHom (algebraMap (Polynomial K) (Localization.Away p)))
abbrev inclusion := onLine p ≫ chart K

instance : IsOpenImmersion (onLine p) := Scheme.isOpenImmersion_SpecMap_localizationAway (R := .of (Polynomial K)) p

abbrev scalars : K →+* Localization.Away p :=
  (algebraMap (Polynomial K) (Localization.Away p)).comp Polynomial.C

theorem inclusion_over :
    inclusion p ≫ ProjectiveLine K ↘ Spec (CommRingCat.of K) =
      Spec.map (CommRingCat.ofHom (scalars p)) := by
  rw [inclusion,Category.assoc,chart_over,onLine,← Spec.map_comp]
  rfl

end
end RationalCurves.Extension
