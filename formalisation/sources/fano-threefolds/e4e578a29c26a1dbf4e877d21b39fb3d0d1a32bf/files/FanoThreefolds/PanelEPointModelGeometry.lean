import FanoThreefolds.PanelEPointCurveCoefficientDomainIntegral
import FanoThreefolds.PanelEPointCurveCoefficientAscent
import StacksFrontier.AlgebraicGeometry.ProjBaseChange.IsIso
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Projective

noncomputable section
open AlgebraicGeometry CategoryTheory Stacks.HomogeneousIdeal
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

namespace FanoThreefolds.PanelE.PointProjAtlas
universe u v w
attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

private theorem projective_equations_of_integral {k : Type*} [Field k] {n : ℕ}
    (I : HomogeneousIdeal (polyGrading k n)) [IsIntegral (AlgebraicGeometry.Proj (quotientGrading I))] :
    IsProjectiveVariety k (quotientInclusion I ≫ projToSpecCoeff k n) := by
  let j := quotientInclusion I
  let t := j ≫ projToSpecCoeff k n
  let e := (Stacks.AlgebraicGeometry.ProjBaseChange.polynomialComparison k n).iso
  let S := Spec (.of k)
  let p := projToSpecCoeff k n
  have tri : e.hom ≫ p = (projectiveSpaceOver n S ↘ S) :=
    (Stacks.AlgebraicGeometry.ProjBaseChange.polynomialComparison k n).toBase
  have proj : IsProjectiveMorphism t :=
    ⟨n, j ≫ e.inv, inferInstance, (Category.assoc _ _ _).trans (congrArg (j ≫ ·)
      ((congrArg (e.inv ≫ ·) tri.symm).trans (e.inv_hom_id_assoc p)))⟩
  letI : IsProper t := isProper_of_isProjectiveMorphism t proj
  exact { toIsVariety := { toIsIntegral := inferInstance }, isProjective := proj }

/-- The same finite equations give smooth projective integral threefolds
over the coefficient field and its second embedding. Only the original
variety and its identification with the first extension are assumed. -/
theorem geometry_of_original_equation_model {E : Type u} [Field E] [IsAlgClosed E]
    {n m : ℕ} (d : Fin m → ℕ) (F : ∀ a, polyGrading E n (d a))
    (k : Type v) [Field k] [Algebra E k] (L : Type w) [Field L] [Algebra E L]
    {X : Scheme.{v}} [IsIntegral X] (s : X ⟶ Spec (.of k)) [Smooth s] (dim : topologicalKrullDim X = 3) :
    let G := extendForms d F (algebraMap E k)
    let H := extendForms d F (algebraMap E L)
    let Z := AlgebraicGeometry.Proj (quotientGrading (equationsIdeal d F))
    let W := AlgebraicGeometry.Proj (quotientGrading (equationsIdeal d H))
    let sZ := quotientInclusion (equationsIdeal d F) ≫ projToSpecCoeff E n
    let sW := quotientInclusion (equationsIdeal d H) ≫ projToSpecCoeff L n
    ∀ e : X ≅ AlgebraicGeometry.Proj (quotientGrading (equationsIdeal d G)),
      e.hom ≫ (quotientInclusion (equationsIdeal d G) ≫ projToSpecCoeff k n) = s →
        (IsProjectiveVariety E sZ ∧ Smooth sZ ∧ topologicalKrullDim Z = 3) ∧
        (IsProjectiveVariety L sW ∧ Smooth sW ∧ topologicalKrullDim W = 3) := by
  intro G H Z W sZ sW e overBase
  let sG := quotientInclusion (equationsIdeal d G) ≫ projToSpecCoeff k n
  have right : e.inv ≫ s = sG := by rw [← overBase, e.inv_hom_id_assoc]
  have smoothG : Smooth sG := by
    rw [← right]
    infer_instance
  have smoothZ := (smooth_iff_coefficientExtension d F k).2 smoothG
  have smoothW := (smooth_iff_coefficientExtension d F L).1 smoothZ
  letI : IsIntegral (AlgebraicGeometry.Proj (quotientGrading (equationsIdeal d F))) :=
    integral_of_smooth_presentedIso d F k s e overBase
  letI : IsIntegral (AlgebraicGeometry.Proj (quotientGrading (equationsIdeal d H))) :=
    integral_coefficientExtension_of_isAlgClosed d F L
  have dimZ : topologicalKrullDim Z = 3 :=
    (dimension_eq_coefficientExtension d F k).trans
      ((IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph).symm.trans dim)
  exact ⟨⟨projective_equations_of_integral _, smoothZ, dimZ⟩,
    ⟨projective_equations_of_integral _, smoothW, (dimension_eq_coefficientExtension d F L).symm.trans dimZ⟩⟩

end FanoThreefolds.PanelE.PointProjAtlas
