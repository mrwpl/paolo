import FanoThreefolds.PanelBProposal

open AlgebraicGeometry CategoryTheory MonoidalCategory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds.PanelE.API20261208.GenusEight

/-- Coordinates in increasing-pair order 01,02,03,04,05,12,13,14,15,23,24,25,34,35,45. -/
noncomputable def threeTermQuadric (k : Type u) [Field k]
    (a b c d e f : Fin 15) : polyGrading k 14 2 :=
  ⟨MvPolynomial.X a * MvPolynomial.X b - MvPolynomial.X c * MvPolynomial.X d +
      MvPolynomial.X e * MvPolynomial.X f,
    (((MvPolynomial.isHomogeneous_X k a).mul (MvPolynomial.isHomogeneous_X k b)).sub
      ((MvPolynomial.isHomogeneous_X k c).mul (MvPolynomial.isHomogeneous_X k d))).add
      ((MvPolynomial.isHomogeneous_X k e).mul (MvPolynomial.isHomogeneous_X k f))⟩

/-- All fifteen increasing four-index Plücker quadrics of Gr(2,6). -/
noncomputable def pluckerQuadrics (k : Type u) [Field k] : Fin 15 → polyGrading k 14 2 :=
  ![threeTermQuadric k 0 9 1 6 2 5,
    threeTermQuadric k 0 10 1 7 3 5,
    threeTermQuadric k 0 11 1 8 4 5,
    threeTermQuadric k 0 12 2 7 3 6,
    threeTermQuadric k 0 13 2 8 4 6,
    threeTermQuadric k 0 14 3 8 4 7,
    threeTermQuadric k 1 12 2 10 3 9,
    threeTermQuadric k 1 13 2 11 4 9,
    threeTermQuadric k 1 14 3 11 4 10,
    threeTermQuadric k 2 14 3 13 4 12,
    threeTermQuadric k 5 12 6 10 7 9,
    threeTermQuadric k 5 13 6 11 8 9,
    threeTermQuadric k 5 14 7 11 8 10,
    threeTermQuadric k 6 14 7 13 8 12,
    threeTermQuadric k 9 14 10 13 11 12]

noncomputable def formIdeal (k : Type u) [Field k] (d : ℕ) (F : polyGrading k 14 d) :
    (AlgebraicGeometry.Proj (polyGrading k 14)).IdealSheafData :=
  letI := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf
    (polyGrading k 14) (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 14) (d : ℤ)
  zeroScheme _ (twistingSheaf (polyGrading k 14) (d : ℤ))
    (degreeSection (polyGrading k 14) d F)

noncomputable def grassmannIdeal (k : Type u) [Field k] :
    (AlgebraicGeometry.Proj (polyGrading k 14)).IdealSheafData :=
  ⨆ i : Fin 15, formIdeal k 2 (pluckerQuadrics k i)

/-- Literal five-hyperplane section of the actual Plücker scheme in P14. -/
noncomputable def sectionIdeal (k : Type u) [Field k]
    (L : Fin 5 → polyGrading k 14 1) :
    (AlgebraicGeometry.Proj (polyGrading k 14)).IdealSheafData :=
  grassmannIdeal k ⊔ ⨆ i : Fin 5, formIdeal k 1 (L i)

noncomputable abbrev sectionTwist {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 14)) (n : ℤ) : X.Modules :=
  (Scheme.Modules.pullback j).obj (twistingSheaf (polyGrading k 14) n)

/-- All invariant claims concern the given scheme and its actual restricted hyperplane sheaf. -/
def ModelConclusion {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 14)) : Prop :=
  let s := j ≫ projToSpecCoeff k 14
  let H := sectionTwist j 1
  let w := canonicalBundle s
  let A := sheafDual w
  IsProjectiveVariety k s ∧ Smooth s ∧ IsIntegral X ∧
    ∃ (dim : topologicalKrullDim X = 3) (_ : IsProper s)
      (_ : Stacks.Ample.IsInvertibleModule X H)
      (_ : Stacks.Ample.IsInvertibleModule X w)
      (invA : Stacks.Ample.IsInvertibleModule X A),
      Nonempty (w ≅ sectionTwist j (-1)) ∧ Nonempty (A ≅ H) ∧
      Scheme.Modules.IsAmple X H ∧ Scheme.Modules.IsAmple X A ∧
      selfIntersectionNumber k s (𝟙 X) 3 dim.le H = 14 ∧
      selfIntersectionNumber k s (𝟙 X) 3 dim.le A = 14 ∧
      (∀ g : ℤ, selfIntersectionNumber k s (𝟙 X) 3 dim.le A = 2*g-2 ↔ g = 8) ∧
      ∃ h : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H,
        Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H h)) ∧
        MMP.Mori.picardNumber s = 1 ∧
        IsGreatest {n : ℤ | 0 < n ∧ ∃ c : X.picardGroup,
          X.picardClass A ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 invA) = n • c} 1

def GenusEightConstructionStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 14)) [IsClosedImmersion j]
    (L : Fin 5 → polyGrading k 14 1), LinearIndependent k L →
    j.ker = sectionIdeal k L → Smooth (j ≫ projToSpecCoeff k 14) →
    topologicalKrullDim X = 3 → ModelConclusion j

def ExpandedGenusEightConstructionStatement : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (Y : Scheme.{u})
    (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading K 14)) [IsClosedImmersion i]
    (eqns : Fin 5 → polyGrading K 14 1), LinearIndependent K eqns →
    i.ker = sectionIdeal K eqns → Smooth (i ≫ projToSpecCoeff K 14) →
    topologicalKrullDim Y = 3 → ModelConclusion i

example : GenusEightConstructionStatement.{u} = ExpandedGenusEightConstructionStatement.{u} := rfl
end FanoThreefolds.PanelE.API20261208.GenusEight
