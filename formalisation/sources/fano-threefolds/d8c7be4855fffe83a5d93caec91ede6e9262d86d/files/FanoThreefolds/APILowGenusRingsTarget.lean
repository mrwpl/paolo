import FanoThreefolds.PanelGRankOneTarget
import FanoThreefolds.RecognitionSectionsMember
import Mathlib.RingTheory.Regular.RegularSequence
import StacksFrontier.AlgebraicGeometry.Curves.GenusOne.SectionRingData

open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory
open AlgebraicGeometry.GenusOne (gradingK)
open Stacks.GradedSections (sectionRing)
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
  Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso Stacks.SheafInternalHom.isLocalization_sheafify
  Stacks.SheafInternalHom.monoidalCategory Stacks.SheafInternalHom.sheafifyMonoidal
  Stacks.SheafInternalHom.braidedCategory Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory Stacks.SectionRingGeometric.schemePreadditive
  Stacks.SectionRingGeometric.schemeTensorRightAdditive
  Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections.sectionAlgebra
  Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections.globalSectionsModule
  FanoThreefolds.recognitionDivisorInvertible
namespace FanoThreefolds.PanelE.API20261207

/-- Complete weighted presentation of the ACTUAL intrinsic section ring, with grading,
surjectivity, full polynomial kernel and a regular sequence. -/
def WeightedPresentation {k : Type u} [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    (n c : ℕ) (weights : Fin n → ℕ) (degrees : Fin c → ℕ)
    (shape : Fin c → MvPolynomial (Fin n) k → Prop) : Prop :=
  ∃ (F : Fin c → MvPolynomial (Fin n) k)
    (φ : MvPolynomial (Fin n) k →ₐ[k] sectionRing A),
    (∀ i : Fin n, φ (MvPolynomial.X i) ∈ gradingK A k (weights i)) ∧
    Function.Surjective φ ∧ RingHom.ker φ.toRingHom = Ideal.span (Set.range F) ∧
    RingTheory.Sequence.IsRegular (MvPolynomial (Fin n) k) (List.ofFn F) ∧
    (∀ j : Fin c, ∀ d : Fin n →₀ ℕ, d ∈ (F j).support →
      ∑ i : Fin n, d i * weights i = degrees j) ∧
    (∀ j, shape j (F j))

/-- No occurrence of the distinguished cover coordinate. -/
def NoCoverVariable {k : Type u} [Field k] {n : ℕ} (j : Fin n)
    (F : MvPolynomial (Fin n) k) : Prop := ∀ d ∈ F.support, d j = 0

/-- The cover relation is monic y² plus a polynomial in the base coordinates only. -/
def DoubleEquation {k : Type u} [Field k] {n : ℕ} (j : Fin n)
    (F : MvPolynomial (Fin n) k) : Prop :=
  F.coeff (Finsupp.single j 2) = 1 ∧
    ∀ d ∈ F.support, d ≠ Finsupp.single j 2 → d j = 0

def LowGenusRingsStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3),
    let A := sheafDual (canonicalBundle s)
    letI invA : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
    let cls := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 invA
    Scheme.Modules.IsAmple X A → MMP.Mori.picardNumber s = 1 →
    IsGreatest {n : ℤ | 0 < n ∧ ∃ B : X.picardGroup, X.picardClass A cls = n • B} 1 →
    letI : X.Over (Spec (.of k)) := ⟨s⟩
    (selfIntersectionNumber k s (𝟙 X) 3 dim.le A = 2 →
      WeightedPresentation (k := k) A 5 1 (fun i => if i.val = 4 then 3 else 1)
        (fun _ => 6) (fun _ F => DoubleEquation (⟨4, by decide⟩ : Fin 5) F)) ∧
    (selfIntersectionNumber k s (𝟙 X) 3 dim.le A = 4 →
      WeightedPresentation (k := k) A 5 1 (fun _ => 1) (fun _ => 4) (fun _ _ => True) ∨
      WeightedPresentation (k := k) A 6 2 (fun i => if i.val = 5 then 2 else 1)
        (fun i => if i.val = 0 then 2 else 4)
        (fun i F => if i.val = 0 then NoCoverVariable (⟨5, by decide⟩ : Fin 6) F
          else DoubleEquation (⟨5, by decide⟩ : Fin 6) F)) ∧
    (selfIntersectionNumber k s (𝟙 X) 3 dim.le A = 6 →
      WeightedPresentation (k := k) A 6 2 (fun _ => 1)
        (fun i => if i.val = 0 then 2 else 3) (fun _ _ => True)) ∧
    (selfIntersectionNumber k s (𝟙 X) 3 dim.le A = 8 →
      WeightedPresentation (k := k) A 7 3 (fun _ => 1) (fun _ => 2) (fun _ _ => True))

/-- Complete weighted presentation of the ACTUAL intrinsic section ring, with grading,
surjectivity, full polynomial kernel and a regular sequence. -/
def ExpandedPresentation {k : Type u} [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    (n c : ℕ) (weights : Fin n → ℕ) (degrees : Fin c → ℕ)
    (shape : Fin c → MvPolynomial (Fin n) k → Prop) : Prop :=
  ∃ (F : Fin c → MvPolynomial (Fin n) k)
    (φ : MvPolynomial (Fin n) k →ₐ[k] sectionRing A),
    (∀ i : Fin n, φ (MvPolynomial.X i) ∈ gradingK A k (weights i)) ∧
    Function.Surjective φ ∧ RingHom.ker φ.toRingHom = Ideal.span (Set.range F) ∧
    RingTheory.Sequence.IsRegular (MvPolynomial (Fin n) k) (List.ofFn F) ∧
    (∀ j : Fin c, ∀ d : Fin n →₀ ℕ, d ∈ (F j).support →
      ∑ i : Fin n, d i * weights i = degrees j) ∧
    (∀ j, shape j (F j))

/-- No occurrence of the distinguished cover coordinate. -/
def ExpandedNoCoverVariable {k : Type u} [Field k] {n : ℕ} (j : Fin n)
    (F : MvPolynomial (Fin n) k) : Prop := ∀ d ∈ F.support, d j = 0

/-- The cover relation is monic y² plus a polynomial in the base coordinates only. -/
def ExpandedDoubleEquation {k : Type u} [Field k] {n : ℕ} (j : Fin n)
    (F : MvPolynomial (Fin n) k) : Prop :=
  F.coeff (Finsupp.single j 2) = 1 ∧
    ∀ d ∈ F.support, d ≠ Finsupp.single j 2 → d j = 0

def ExpandedLowGenusRings : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3),
    let A := sheafDual (canonicalBundle s)
    letI invA : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
    let cls := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 invA
    Scheme.Modules.IsAmple X A → MMP.Mori.picardNumber s = 1 →
    IsGreatest {n : ℤ | 0 < n ∧ ∃ B : X.picardGroup, X.picardClass A cls = n • B} 1 →
    letI : X.Over (Spec (.of k)) := ⟨s⟩
    (selfIntersectionNumber k s (𝟙 X) 3 dim.le A = 2 →
      ExpandedPresentation (k := k) A 5 1 (fun i => if i.val = 4 then 3 else 1)
        (fun _ => 6) (fun _ F => ExpandedDoubleEquation (⟨4, by decide⟩ : Fin 5) F)) ∧
    (selfIntersectionNumber k s (𝟙 X) 3 dim.le A = 4 →
      ExpandedPresentation (k := k) A 5 1 (fun _ => 1) (fun _ => 4) (fun _ _ => True) ∨
      ExpandedPresentation (k := k) A 6 2 (fun i => if i.val = 5 then 2 else 1)
        (fun i => if i.val = 0 then 2 else 4)
        (fun i F => if i.val = 0 then ExpandedNoCoverVariable (⟨5, by decide⟩ : Fin 6) F
          else ExpandedDoubleEquation (⟨5, by decide⟩ : Fin 6) F)) ∧
    (selfIntersectionNumber k s (𝟙 X) 3 dim.le A = 6 →
      ExpandedPresentation (k := k) A 6 2 (fun _ => 1)
        (fun i => if i.val = 0 then 2 else 3) (fun _ _ => True)) ∧
    (selfIntersectionNumber k s (𝟙 X) 3 dim.le A = 8 →
      ExpandedPresentation (k := k) A 7 3 (fun _ => 1) (fun _ => 2) (fun _ _ => True))

example : LowGenusRingsStatement.{u} = ExpandedLowGenusRings.{u} := rfl
end FanoThreefolds.PanelE.API20261207
