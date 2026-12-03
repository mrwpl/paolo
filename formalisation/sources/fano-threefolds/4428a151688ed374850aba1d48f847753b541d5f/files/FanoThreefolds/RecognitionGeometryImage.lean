import FanoThreefolds.RecognitionGeometryEuler

open CategoryTheory AlgebraicGeometry TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

namespace FanoThreefolds

variable {k : Type u} [Field k] {X Y : Scheme.{u}}

/-- The twist Euler characteristic uses the same original field and agrees for two
isomorphic presentations over projective four-space. -/
theorem embeddedTwistEuler_eq_of_overIso (e : X ≅ Y)
    (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 4)) [IsClosedImmersion i]
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 4)) [IsClosedImmersion j]
    (triangle : e.hom ≫ i = j) (a : ℤ) :
    embeddedTwistEuler j a = embeddedTwistEuler i a := by
  subst j
  let p := projToSpecCoeff k 4
  simp only [embeddedTwistEuler, eulerCharacteristic_eq_finsum]
  refine finsum_congr fun q => ?_
  have hiso := finrank_cohomologyOverField_eq_of_iso k (e.hom ≫ i ≫ p)
    (restrictedTwistOverIso e i _ rfl a) q
  have hbase := finrank_cohomologyOverField_pullback k e.hom (i ≫ p) (restrictedTwist i a) q
  rw [Category.assoc]
  exact congrArg (fun n : ℕ => (-1 : ℤ) ^ q * (n : ℤ)) (hiso.symm.trans hbase)

/-- An integral threefold embedded in `P⁴` whose restricted inverse square has
Euler characteristic `−1` has the precise scheme ideal of a nonzero cubic. -/
theorem exists_cubic_of_embedded_inverseSquare [IsIntegral X]
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 4)) [IsClosedImmersion j]
    (hd : topologicalKrullDim X = 3) (hχ : embeddedTwistEuler j (-2) = -1) :
    ∃ F : polyGrading k 4 3, (F : MvPolynomial (Fin 5) k) ≠ 0 ∧ j.ker = cubicIdeal k F := by
  obtain ⟨d, F, hF, hJ⟩ := exists_equation_of_embedded_threefold j hd
  let J := fourSpaceEquationIdeal F
  have hker : j.ker = J := hJ
  let g := IsClosedImmersion.lift J.subschemeι j (by rw [Scheme.IdealSheafData.ker_subschemeι, hker])
  letI : IsIso g := IsClosedImmersion.isIso_lift _ _ (by rw [Scheme.IdealSheafData.ker_subschemeι, hker])
  have triangle : g ≫ J.subschemeι = j := IsClosedImmersion.lift_fac _ _ _
  have hvalue := (embeddedTwistEuler_eq_of_overIso (asIso g) J.subschemeι j triangle (-2)).trans
    (equation_inverseSquare_euler F hF)
  rw [hχ] at hvalue
  have hchoose : (d + 1).choose 4 = 1 := by omega
  have halt := Nat.choose_eq_one_iff.mp hchoose
  have he : d = 3 := by omega
  subst d
  exact ⟨F, hF, hJ⟩

end FanoThreefolds
