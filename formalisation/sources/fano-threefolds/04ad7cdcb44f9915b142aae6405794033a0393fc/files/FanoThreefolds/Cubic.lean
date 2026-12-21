import FanoThreefolds.CubicTransport
import FanoThreefolds.TensorSquareCube
import FanoThreefolds.CubicDegree

open CategoryTheory AlgebraicGeometry TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

attribute [local instance] MvPolynomial.gradedAlgebra
universe u

namespace FanoThreefolds

/-- Every supplied smooth nonzero cubic hypersurface in P⁴ over k is a Fano threefold
with canonical sheaf H⁻², hyperplane cube three and anticanonical volume twenty-four. -/
theorem cubicThreefoldStatement_proved : CubicThreefoldStatement.{u} := by
  intro k _ _ _ X j _ F hF hJ hs
  let J := cubicIdeal k F
  let i := J.subschemeι
  let p := projToSpecCoeff k 4
  let t := cubicStructure k F
  let s := j ≫ p
  obtain ⟨e, he⟩ := exists_equationPresentation j F hJ
  have triangle : e.hom ≫ i = j := he
  have structure_eq : e.hom ≫ t = s := by
    change e.hom ≫ i ≫ p = j ≫ p
    rw [← Category.assoc, triangle]
  have inverse : e.inv ≫ s = t := by rw [← structure_eq, e.inv_hom_id_assoc]
  have ht : Smooth t := by
    letI : Smooth s := hs
    rw [← inverse]
    infer_instance
  obtain ⟨projY, _, dimY⟩ := cubicEquation_geometry k F hF ht
  obtain ⟨projX, intX, dimX⟩ := threefoldGeometryOverIso e s t structure_eq projY dimY
  letI : IsIntegral X := intX
  letI : IsProper s := isProper_of_isProjectiveMorphism s projX.isProjective
  letI : IsProper t := isProper_of_isProjectiveMorphism t projY.isProjective
  obtain ⟨wY⟩ := cubicEquation_canonicalTwist k F hF ht
  let wX := canonicalTwistOverIso e i j triangle wY
  obtain ⟨hH, hw, hA, inverseSquare, ⟨anti⟩, ample⟩ := polarization_of_canonicalTwist j wX
  letI : Stacks.Ample.IsInvertibleModule X (restrictedTwist j 1) := hH
  letI : Stacks.Ample.IsInvertibleModule X (sheafDual (canonicalBundle s)) := hA
  letI : Stacks.Ample.IsInvertibleModule J.subscheme (restrictedTwist i 1) :=
    (polarization_of_canonicalTwist i wY).choose
  have cube : selfIntersectionNumber k s (𝟙 X) 3 dimX.le (restrictedTwist j 1) = 3 :=
    (hyperplaneCubeOverIso e i j triangle dimX dimY).trans (cubicEquation_hyperplaneCube k F hF dimY)
  refine ⟨projX, hs, intX, dimX, inferInstanceAs (IsProper s), hH, hw, hA,
    ⟨wX⟩, inverseSquare, ⟨anti⟩, ample, cube, ?_⟩
  rw [cube_of_tensorSquare s dimX.le (restrictedTwist j 1) (sheafDual (canonicalBundle s)) anti, cube]
  norm_num

end FanoThreefolds
