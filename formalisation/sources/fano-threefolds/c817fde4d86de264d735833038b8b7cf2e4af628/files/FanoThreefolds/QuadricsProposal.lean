import FanoThreefolds.RecognitionPairKernel
import FanoThreefolds.CubicInvariantsProposal
import Mathlib.RingTheory.Regular.RegularSequence

open CategoryTheory AlgebraicGeometry MonoidalCategory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open Stacks.Ample (tensorPowModule)
universe u
attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

namespace FanoThreefolds

@[instance_reducible] noncomputable local instance quadricsProposalMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- The ordinary zero ideal of a homogeneous quadric on polynomial projective five-space. -/
noncomputable def quadricIdeal (k : Type u) [Field k] (F : polyGrading k 5 2) :
    (AlgebraicGeometry.Proj (polyGrading k 5)).IdealSheafData :=
  letI := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf
    (polyGrading k 5) (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 5) (2 : ℤ)
  zeroScheme _ (twistingSheaf (polyGrading k 5) (2 : ℤ)) (degreeSection (polyGrading k 5) 2 F)

/-- The ordered pair is a regular sequence on its own polynomial ring. -/
def IsRegularQuadricPair {k : Type u} [Field k] (F G : polyGrading k 5 2) : Prop :=
  RingTheory.Sequence.IsRegular (MvPolynomial (Fin 6) k)
    [(F : MvPolynomial (Fin 6) k), (G : MvPolynomial (Fin 6) k)]

noncomputable abbrev quadricsTwist {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 5)) (n : ℤ) : X.Modules :=
  (Scheme.Modules.pullback j).obj (twistingSheaf (polyGrading k 5) n)

/-- Euler characteristics at all integers and section dimensions at nonnegative integers. -/
def IndexTwoHilbertStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H],
    Scheme.Modules.IsAmple X H → Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H) →
    let d := selfIntersectionNumber k s (𝟙 X) 3 hd.le H
    let P := tensorPowModule X H
    letI (n : ℤ) : (P n).IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k s (P n)
    (∀ n : ℤ, 6 * eulerCharacteristic k s (P n) = d*n*(n+1)*(n+2) + 6*(n+1)) ∧
    (∀ m : ℕ, let n : ℤ := m
      6 * (Module.finrank k (globalSectionsOverField k s (P n)) : ℤ) = d*n*(n+1)*(n+2) + 6*(n+1)) ∧
    (Module.finrank k (globalSectionsOverField k s H) : ℤ) = d + 2 ∧
    (Module.finrank k (globalSectionsOverField k s (P 2)) : ℤ) = 4*d + 3

/-- The restriction of linear forms is bijective, so the displayed embedding uses the complete system. -/
def HasPolarizedTwoQuadrics {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
    (H : X.Modules) : Prop :=
  ∃ j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 5), IsClosedImmersion j ∧
    j ≫ projToSpecCoeff k 5 = s ∧ Nonempty (quadricsTwist j 1 ≅ H) ∧
    Function.Bijective (pullbackSectionTop j (twistingSheaf (polyGrading k 5) 1)) ∧
    ∃ F G : polyGrading k 5 2, IsRegularQuadricPair F G ∧ j.ker = quadricIdeal k F ⊔ quadricIdeal k G

def IntrinsicTwoQuadricsRecognitionStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H],
    Scheme.Modules.IsAmple X H → Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H) →
    selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 4 →
    Module.finrank k (globalSectionsOverField k s H) = 6 ∧ PolarizationVeryAmple s H ∧
    HasPolarizedTwoQuadrics s H

/-- Geometry and invariants of the supplied intersection over the coefficient field. -/
def TwoQuadricsConclusion {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 5)) : Prop :=
  let s := j ≫ projToSpecCoeff k 5
  let H := quadricsTwist j 1
  let w := canonicalBundle s
  let A := sheafDual w
  IsProjectiveVariety k s ∧ Smooth s ∧ IsIntegral X ∧
    ∃ (hd : topologicalKrullDim X = 3) (_hp : IsProper s)
      (hH : Stacks.Ample.IsInvertibleModule X H) (_hw : Stacks.Ample.IsInvertibleModule X w)
      (_hA : Stacks.Ample.IsInvertibleModule X A),
      Nonempty (w ≅ quadricsTwist j (-2)) ∧ Nonempty (A ≅ H ⊗ H) ∧
      Scheme.Modules.IsAmple X H ∧ Scheme.Modules.IsAmple X A ∧
      selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 4 ∧ selfIntersectionNumber k s (𝟙 X) 3 hd.le A = 32 ∧
      ∃ h : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H,
        Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H h)) ∧ MMP.Mori.picardNumber s = 1 ∧
        Nonempty (A ≅ Stacks.SheafOfModules.schemeTensorPower X H h 2) ∧
        ∀ r : ℤ, 0 < r → ∀ (L : X.Modules) (i : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf L),
          Nonempty (A ≅ Stacks.SheafOfModules.schemeTensorPower X L i r) → r ≤ 2

def SmoothTwoQuadricsStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 5)) [IsClosedImmersion j] (F G : polyGrading k 5 2),
    IsRegularQuadricPair F G → j.ker = quadricIdeal k F ⊔ quadricIdeal k G →
    Smooth (j ≫ projToSpecCoeff k 5) → TwoQuadricsConclusion j

def SmoothTwoQuadricsExistenceStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k], ∃ F G : polyGrading k 5 2,
    IsRegularQuadricPair F G ∧ let D := quadricIdeal k F ⊔ quadricIdeal k G
    Nonempty D.subscheme ∧ Smooth (D.subschemeι ≫ projToSpecCoeff k 5)

end FanoThreefolds
