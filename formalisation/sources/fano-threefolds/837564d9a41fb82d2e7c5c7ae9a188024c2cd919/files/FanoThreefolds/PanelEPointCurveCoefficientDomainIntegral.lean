import FanoThreefolds.PanelEPointCurveCoefficientDomain
import FanoThreefolds.PanelEPointProjGeometryTransfer
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.AmpleSmoothIrreducible

open AlgebraicGeometry CategoryTheory
open Stacks.HomogeneousIdeal
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

noncomputable section
namespace FanoThreefolds.PanelE.PointProjAtlas

universe u v
variable {k : Type u} [Field k] {n m : ℕ} (d : Fin m → ℕ)
  (F : ∀ a, polyGrading k n (d a)) (K : Type v) [Field K] [Algebra k K]

/-- If the extended quotient is integral and smooth over its field, then the
original projective quotient is integral. The continuous surjection gives
irreducibility, and descended smoothness gives normality and reducedness. -/
theorem integral_of_smooth_of_coefficientExtension
    [IsIntegral (AlgebraicGeometry.Proj (quotientGrading
      (equationsIdeal d (extendForms d F (algebraMap k K)))))]
    (sm : Smooth (quotientInclusion (equationsIdeal d (extendForms d F (algebraMap k K))) ≫
      projToSpecCoeff K n)) :
    IsIntegral (AlgebraicGeometry.Proj (quotientGrading (equationsIdeal d F))) := by
  let Y := AlgebraicGeometry.Proj (quotientGrading (equationsIdeal d F))
  let q := quotientInclusion (equationsIdeal d F) ≫ projToSpecCoeff k n
  letI : Smooth q := (smooth_iff_coefficientExtension d F K).2 sm
  letI : IsNormal Y := isNormal_of_smooth_over_field q
  letI : IrreducibleSpace Y := irreducible_of_coefficientExtension d F K
  exact isIntegral_of_irreducibleSpace_of_isReduced Y

/-- The test starts with the actual supplied integral smooth variety and an
isomorphism over its ground field to the extended presentation. -/
theorem integral_of_smooth_presentedIso {X : Scheme.{v}} [IsIntegral X]
    (s : X ⟶ Spec (.of K)) [Smooth s]
    (e : X ≅ AlgebraicGeometry.Proj (quotientGrading
      (equationsIdeal d (extendForms d F (algebraMap k K)))))
    (tri : e.hom ≫ (quotientInclusion (equationsIdeal d (extendForms d F (algebraMap k K))) ≫
      projToSpecCoeff K n) = s) :
    IsIntegral (AlgebraicGeometry.Proj (quotientGrading (equationsIdeal d F))) := by
  let Y := AlgebraicGeometry.Proj (quotientGrading (equationsIdeal d (extendForms d F (algebraMap k K))))
  let q := quotientInclusion (equationsIdeal d (extendForms d F (algebraMap k K))) ≫ projToSpecCoeff K n
  letI : IsIntegral Y := IsIntegral.of_isIso e.hom
  have back : e.inv ≫ s = q := by rw [← tri, e.inv_hom_id_assoc]
  have smooth : Smooth (e.inv ≫ s) := inferInstance
  have smoothQ : Smooth q := (congrArg (fun h => Smooth h) back).mp smooth
  exact integral_of_smooth_of_coefficientExtension d F K smoothQ

end FanoThreefolds.PanelE.PointProjAtlas
