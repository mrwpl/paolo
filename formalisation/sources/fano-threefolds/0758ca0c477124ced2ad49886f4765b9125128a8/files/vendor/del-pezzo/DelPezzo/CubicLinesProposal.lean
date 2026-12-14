import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.IdealSheafOfHypersurface
import StacksFrontier.AlgebraicGeometry.ProjClosedImmersion.KerQuotient
import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Comparison
import StacksFrontier.AlgebraicGeometry.ProjTwistRank.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

open CategoryTheory AlgebraicGeometry
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)

universe u

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

namespace DelPezzo.CubicLines

/-- The ideal of the zero scheme of a homogeneous equation in projective three-space. -/
noncomputable def equationIdeal (k : Type u) [Field k] {d : ℕ} (F : polyGrading k 3 d) :
    (AlgebraicGeometry.Proj (polyGrading k 3)).IdealSheafData :=
  letI := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf
    (polyGrading k 3) (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 3)
    (d : ℤ)
  zeroScheme _ (twistingSheaf (polyGrading k 3) (d : ℤ)) (degreeSection (polyGrading k 3) d F)

/-- An embedded projective line is the closed image of the Proj map of a graded
quotient of the homogeneous coordinate ring onto the binary polynomial ring over k. -/
def IsLinearLine (k : Type u) [Field k]
    (L : (AlgebraicGeometry.Proj (polyGrading k 3)).IdealSheafData) : Prop :=
  ∃ (φ : polyGrading k 3 →+*ᵍ polyGrading k 1) (hs : Function.Surjective φ),
    (∀ a : k, φ (MvPolynomial.C a) = MvPolynomial.C a) ∧
      L = (AlgebraicGeometry.Proj.map φ (AlgebraicGeometry.Proj.irrelevant_le_map_of_surjective φ hs)).ker

end DelPezzo.CubicLines

namespace DelPezzo

/-- Exactly twenty-seven distinct embedded lines on every smooth cubic hypersurface. -/
def TwentySevenLinesStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (X : Scheme.{u}) (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 3)) [IsClosedImmersion j]
    (F : polyGrading k 3 3), (F : MvPolynomial (Fin 4) k) ≠ 0 →
      j.ker = CubicLines.equationIdeal k F → Smooth (j ≫ projToSpecCoeff k 3) →
      Nonempty (Fin 27 ≃ {L : (AlgebraicGeometry.Proj (polyGrading k 3)).IdealSheafData //
        CubicLines.IsLinearLine k L ∧ j.ker ≤ L})

end DelPezzo
