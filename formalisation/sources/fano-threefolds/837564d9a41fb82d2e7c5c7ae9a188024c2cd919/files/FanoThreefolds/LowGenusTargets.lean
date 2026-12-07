import FanoThreefolds.PanelEDoubleQuadricTarget
import FanoThreefolds.PanelEGenusFourTarget
import FanoThreefolds.PanelEGenusFiveTarget

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)

universe u
namespace FanoThreefolds.PanelE.LowGenus

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- Fano, numerical Picard number one and integral Picard index one, with the
specified anticanonical cube. The three named statements use 2g−2. -/
def AtVolume (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3) (volume : ℤ) : Prop :=
  let A := sheafDual (canonicalBundle s)
  letI line := PanelG.threefoldAnticanonicalInvertible s dim
  let cls := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 line
  Scheme.Modules.IsAmple X A ∧ MMP.Mori.picardNumber s = 1 ∧
    IsGreatest {r : ℤ | 0 < r ∧ ∃ L : X.picardGroup, X.picardClass A cls = r • L} 1 ∧
    selfIntersectionNumber k s (𝟙 X) 3 dim.le A = volume

/-- The map is defined over the supplied field and gives the entire intrinsic system. -/
def CompletePolarization (s : X ⟶ Spec (.of k)) {n : ℕ}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k n)) : Prop :=
  j ≫ projToSpecCoeff k n = s ∧
    Nonempty ((Scheme.Modules.pullback j).obj (twistingSheaf (polyGrading k n) 1) ≅
      sheafDual (canonicalBundle s)) ∧
    Function.Bijective (pullbackSectionTop j (twistingSheaf (polyGrading k n) 1))

/-- The degree-two branch uses the actual image of j and a quartic on this smooth quadric. -/
def DoubleQuadricImage (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 4)) : Prop :=
  let i := j.ker.subschemeι
  ∃ Q : polyGrading k 4 2, Q.val ≠ 0 ∧ j.ker = PanelG.quadricThreefoldIdeal k Q ∧
    Smooth (i ≫ projToSpecCoeff k 4) ∧
    ∃ (_ : IsIntegral X) (_ : IsIntegral j.ker.subscheme) (π : X ⟶ j.ker.subscheme)
      (_ : IsFinite π) (_ : IsDominant π), π ≫ i = j ∧ Function.Surjective π ∧
      degreeOver π = 2 ∧ Flat π ∧
      ∃ b : Γ(restrictedTwist i 4, ⊤), b ≠ 0 ∧
        Smooth ((doubleQuadricBranchIdeal i b).subschemeι ≫ i ≫ projToSpecCoeff k 4) ∧
        HasDoubleQuadricAlgebra i π b ∧
        ∃ e : X ≅ DoubleQuadricCover i b, e.hom ≫ doubleQuadricProjection i b = π

def GenusThreePresentation (s : X ⟶ Spec (.of k)) : Prop :=
  ∃ j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 4), IsFinite j ∧ CompletePolarization s j ∧
    ((IsClosedImmersion j ∧ ∃ f : polyGrading k 4 4, f.val ≠ 0 ∧ j.ker = quarticAuxiliaryIdeal f) ∨
      DoubleQuadricImage j)

def GenusFourPresentation (s : X ⟶ Spec (.of k)) : Prop :=
  ∃ j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 5), IsClosedImmersion j ∧ CompletePolarization s j ∧
    ∃ (q : polyGrading k 5 2) (f : polyGrading k 5 3), GenusFour.RegularPair q f ∧
      j.ker = GenusFour.pairIdeal q f

def GenusFivePresentation (s : X ⟶ Spec (.of k)) : Prop :=
  ∃ j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 6), IsClosedImmersion j ∧ CompletePolarization s j ∧
    ∃ q r t : polyGrading k 6 2, GenusFive.RegularTriple q r t ∧ j.ker = GenusFive.tripleIdeal q r t

def GenusThreeRecognitionStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s] (dim : topologicalKrullDim X = 3),
    AtVolume s dim 4 → GenusThreePresentation s

def GenusFourRecognitionStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s] (dim : topologicalKrullDim X = 3),
    AtVolume s dim 6 → GenusFourPresentation s

def GenusFiveRecognitionStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s] (dim : topologicalKrullDim X = 3),
    AtVolume s dim 8 → GenusFivePresentation s

end FanoThreefolds.PanelE.LowGenus
