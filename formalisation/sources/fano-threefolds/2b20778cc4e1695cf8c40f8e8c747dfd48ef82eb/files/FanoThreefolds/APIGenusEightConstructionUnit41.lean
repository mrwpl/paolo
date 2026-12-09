import FanoThreefolds.APIGenusEightConstructionUnit42
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.HypersurfaceSmooth
import StacksFrontier.AlgebraicGeometry.ProjTwistRank.Basic

/-! Import boundary for affine computations with the frozen homogeneous family.
`rawFamily` is definitionally the target vector, without a change of coordinates. -/
open AlgebraicGeometry MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
universe u
namespace FanoThreefolds.PanelE.API20261208.GenusEight.Frame
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
variable (k : Type u) [Field k]
private def eq3 (a b c d e f : Fin 15) : polyGrading k 14 2 :=
  ⟨X a * X b - X c * X d + X e * X f,
    (((isHomogeneous_X k a).mul (isHomogeneous_X k b)).sub
       ((isHomogeneous_X k c).mul (isHomogeneous_X k d))).add
       ((isHomogeneous_X k e).mul (isHomogeneous_X k f))⟩
def rawFamily : Fin 15 → polyGrading k 14 2 :=
  ![eq3 k 0 9 1 6 2 5, eq3 k 0 10 1 7 3 5, eq3 k 0 11 1 8 4 5,
    eq3 k 0 12 2 7 3 6, eq3 k 0 13 2 8 4 6, eq3 k 0 14 3 8 4 7,
    eq3 k 1 12 2 10 3 9, eq3 k 1 13 2 11 4 9, eq3 k 1 14 3 11 4 10,
    eq3 k 2 14 3 13 4 12, eq3 k 5 12 6 10 7 9, eq3 k 5 13 6 11 8 9,
    eq3 k 5 14 7 11 8 10, eq3 k 6 14 7 13 8 12, eq3 k 9 14 10 13 11 12]
abbrev rawFormIdeal (d : ℕ) (F : polyGrading k 14 d) :
    (AlgebraicGeometry.Proj (polyGrading k 14)).IdealSheafData :=
  letI := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf
    (polyGrading k 14) (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 14) (d : ℤ)
  zeroScheme _ (twistingSheaf (polyGrading k 14) (d : ℤ)) (degreeSection (polyGrading k 14) d F)
def rawGrass := ⨆ i : Fin 15, rawFormIdeal k 2 (rawFamily k i)
variable {k}
theorem eval_rawFamily {R : Type*} [CommRing R] (φ : MvPolynomial (Fin 15) k →+* R) (i : Fin 15) :
    φ (rawFamily k i).val = fifteen (fun j => φ (X j)) i := by
  have raw : (rawFamily k i).val = TestSlice.quadValues (fun j => X (R := k) j) i := by
    fin_cases i <;> rfl
  have eqn := raw.trans (congrFun (TestSlice.fifteen_eq_values (fun j => X (R := k) j)).symm i)
  have natural (a b : Fin 6) : φ (entries (fun j => X j) a b) = entries (fun j => φ (X j)) a b := by
    unfold entries; split <;> first | rfl | split <;> simp
  simp only [eqn, fifteen, pf, map_add, map_sub, map_mul, natural]
end
end FanoThreefolds.PanelE.API20261208.GenusEight.Frame
