import DelPezzo.OrdinaryFreshCentre
import DelPezzo.MinimalDelPezzoPlane
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.IdealSheafOfHypersurface

open CategoryTheory AlgebraicGeometry TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)

universe u

namespace DelPezzo

/-- The scheme-theoretic zero ideal of a homogeneous ternary equation, with its
factor multiplicities retained. -/
noncomputable def planeEquationIdeal (k : Type u) [Field k] {d : ℕ}
    (F : polyGrading k 2 d) : (AlgebraicGeometry.Proj (polyGrading k 2)).IdealSheafData :=
  letI := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf
    (polyGrading k 2) (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 2) (d : ℤ)
  zeroScheme _ (twistingSheaf (polyGrading k 2) (d : ℤ)) (degreeSection (polyGrading k 2) d F)

/-- The three incidence conditions of book Definition 2.16. A point is double on
a cubic when its local equation belongs to the square of the maximal ideal. -/
def PlaneGeneralPosition (k : Type u) [Field k]
    (S : Finset (AlgebraicGeometry.Proj (polyGrading k 2))) : Prop :=
  (∀ F : polyGrading k 2 1, (F : MvPolynomial (Fin 3) k) ≠ 0 →
    ∀ T ⊆ S, T.card = 3 → ¬ ∀ p ∈ T, p ∈ (planeEquationIdeal k F).support) ∧
  (∀ F : polyGrading k 2 2, (F : MvPolynomial (Fin 3) k) ≠ 0 →
    ∀ T ⊆ S, T.card = 6 → ¬ ∀ p ∈ T, p ∈ (planeEquationIdeal k F).support) ∧
  (S.card = 8 → ∀ F : polyGrading k 2 3, (F : MvPolynomial (Fin 3) k) ≠ 0 →
    (∀ p ∈ S, p ∈ (planeEquationIdeal k F).support) →
    ∀ p ∈ S, ¬ (planeEquationIdeal k F).stalkIdeal p ≤
      IsLocalRing.maximalIdeal ((AlgebraicGeometry.Proj (polyGrading k 2)).presheaf.stalk p) ^ 2)

/-- Book Theorem 2.17 on the actual blowup of the finite reduced centre over k. -/
def BlowupCriterionStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (S : Finset (AlgebraicGeometry.Proj (polyGrading k 2)))
    (hclosed : ∀ p ∈ S, IsClosed ({p} : Set (AlgebraicGeometry.Proj (polyGrading k 2)))),
    S.card ≤ 8 →
    let hc := OrdinaryCentres.closed_finset S hclosed
    let I := OrdinaryCentres.finiteIdeal S hc
    let b := blowUpToBase I ≫ projToSpecCoeff k 2
    let hX := OrdinaryCentres.finiteBlowup_isSurface (projToSpecCoeff k 2)
      (polynomialPlane_isSmoothProjectiveIntegralSurface k) S hc hclosed
    letI : AlgebraicGeometry.IsProjectiveVariety k b := hX.1
    letI : Smooth b := hX.2.1
    letI : IsLocallyNoetherian (blowUp I) := LocallyOfFiniteType.isLocallyNoetherian b
    letI : IsNormal (blowUp I) := isNormal_of_isRegular _ (isRegular_of_smooth_over_field b)
    letI : CompactSpace (blowUp I) := QuasiCompact.compactSpace_of_compactSpace b
    IsDelPezzoSurface b ↔ PlaneGeneralPosition k S

end DelPezzo
