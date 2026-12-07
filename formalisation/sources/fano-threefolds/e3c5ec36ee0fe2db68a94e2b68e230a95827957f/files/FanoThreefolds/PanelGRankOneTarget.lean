import FanoThreefolds.PanelGIndexBoundVanishing
import FanoThreefolds.PanelGProjectiveSpaceTarget
import FanoThreefolds.PanelGQuadricTarget

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.SheafOfModules (schemeTensorPower)

universe u

namespace FanoThreefolds.PanelG

/-- Smoothness and dimension three give the line bundle needed to state anticanonical
ampleness and integral Picard divisibility. -/
theorem threefoldAnticanonicalInvertible {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [v : IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3) :
    Stacks.Ample.IsInvertibleModule X (sheafDual (canonicalBundle s)) := by
  letI : MMP.Mori.IsVariety k s := v.toIsVariety
  letI : SmoothOfRelativeDimension 3 s :=
    MMP.Intersection.smoothOfRelativeDimension_of_isVariety s 3 dim
  letI : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf (canonicalBundle s) :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2
      (Stacks.Discriminant.isInvertible_relativeDifferentialForms s 3)
  exact (Stacks.SheafOfModules.Invertible.isInvertible_dualSheaf
    X.presheaf X.ringCatIsSheaf (canonicalBundle s)).toAlgebraicGeometry

/-- The ample generator and the greatest anticanonical exponent are supplied together
with a sheaf isomorphism over the original field. -/
def RankOneReductionStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3),
    let A := sheafDual (canonicalBundle s)
    letI invA : Stacks.Ample.IsInvertibleModule X A := threefoldAnticanonicalInvertible s dim
    let a := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 invA
    Scheme.Modules.IsAmple X A → MMP.Mori.picardNumber s = 1 →
    ∃ (H : X.Modules) (h : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H),
      letI := h.toAlgebraicGeometry
      Scheme.Modules.IsAmple X H ∧
      Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H h)) ∧
      ∃ r : ℤ, 1 ≤ r ∧ r ≤ 4 ∧ Nonempty (A ≅ schemeTensorPower X H h r) ∧
        IsGreatest {n : ℤ | 0 < n ∧ ∃ L : X.picardGroup, X.picardClass A a = n • L} r

/-- A polarized isomorphism to the smooth zero scheme of a nonzero homogeneous
quadratic equation in polynomial projective four-space. -/
def HasPolarizedSmoothQuadricModel {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (H : X.Modules) : Prop :=
  ∃ Q : polyGrading k 4 2, (Q : MvPolynomial (Fin 5) k) ≠ 0 ∧
    let D := quadricThreefoldIdeal k Q
    Smooth (D.subschemeι ≫ projToSpecCoeff k 4) ∧
    ∃ e : X ≅ D.subscheme, e.hom ≫ D.subschemeι ≫ projToSpecCoeff k 4 = s ∧
      Nonempty (quadricThreefoldTwist (e.hom ≫ D.subschemeι) 1 ≅ H)

/-- The conventional exact index selects the polarized projective-space or quadric
model. The primitive polarization is an output on the given threefold. -/
def RankOneHighIndexRecognitionStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3),
    let A := sheafDual (canonicalBundle s)
    letI invA : Stacks.Ample.IsInvertibleModule X A := threefoldAnticanonicalInvertible s dim
    let a := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 invA
    Scheme.Modules.IsAmple X A → MMP.Mori.picardNumber s = 1 →
    ∀ r : ℤ, IsGreatest {n : ℤ | 0 < n ∧ ∃ L : X.picardGroup, X.picardClass A a = n • L} r →
    r = 4 ∨ r = 3 →
    ∃ (H : X.Modules) (h : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H),
      letI := h.toAlgebraicGeometry
      Scheme.Modules.IsAmple X H ∧
      Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H h)) ∧
      Nonempty (A ≅ schemeTensorPower X H h r) ∧
      ((r = 4 ∧ HasPolarizedProjectiveThreeSpace s H) ∨
       (r = 3 ∧ HasPolarizedSmoothQuadricModel s H))

/-- Recognition from conventional inputs, invariants of supplied models, and
existence over each permitted field. -/
def RankOneHighIndexPackage : Prop :=
  RankOneHighIndexRecognitionStatement.{u} ∧
  ProjectiveThreeSpaceInvariantsStatement.{u} ∧ ProjectiveThreeSpaceExistenceStatement.{u} ∧
  SmoothQuadricThreefoldStatement.{u} ∧ SmoothQuadricThreefoldExistenceStatement.{u}

namespace Audit

def ExpandedRankOneReduction : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (Y : Scheme.{u})
    (f : Y ⟶ Spec (.of K)) [IsProjectiveVariety K f] [Smooth f]
    (dim : topologicalKrullDim Y = 3),
    let A := Stacks.SheafOfModules.dualSheaf Y.presheaf Y.ringCatSheaf.2
      (Scheme.Hom.relativeDifferentialForms f 3)
    letI lineA : Stacks.Ample.IsInvertibleModule Y A := threefoldAnticanonicalInvertible f dim
    let a := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 lineA
    Scheme.Modules.IsAmple Y A →
    (Module.rank ℝ (MMP.Mori.OneCycle ℝ f ⧸ MMP.Mori.OneCycle.numericallyTrivial f)).toENat = 1 →
    ∃ (L : Y.Modules) (line : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L),
      letI := line.toAlgebraicGeometry
      Scheme.Modules.IsAmple Y L ∧ Function.Bijective (fun m : ℤ => m • Y.picardClass L line) ∧
      ∃ m : ℤ, 1 ≤ m ∧ m ≤ 4 ∧ Nonempty (A ≅ Stacks.SheafOfModules.schemeTensorPower Y L line m) ∧
        IsGreatest {j : ℤ | 0 < j ∧ ∃ c : Y.picardGroup, Y.picardClass A a = j • c} m

def ExpandedRankOneHighIndexRecognition : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (Y : Scheme.{u})
    (f : Y ⟶ Spec (.of K)) [IsProjectiveVariety K f] [Smooth f]
    (dim : topologicalKrullDim Y = 3),
    let A := Stacks.SheafOfModules.dualSheaf Y.presheaf Y.ringCatSheaf.2
      (Scheme.Hom.relativeDifferentialForms f 3)
    letI lineA : Stacks.Ample.IsInvertibleModule Y A := threefoldAnticanonicalInvertible f dim
    let a := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 lineA
    Scheme.Modules.IsAmple Y A →
    (Module.rank ℝ (MMP.Mori.OneCycle ℝ f ⧸ MMP.Mori.OneCycle.numericallyTrivial f)).toENat = 1 →
    ∀ m : ℤ, IsGreatest {j : ℤ | 0 < j ∧ ∃ c : Y.picardGroup, Y.picardClass A a = j • c} m →
    m = 4 ∨ m = 3 →
    ∃ (L : Y.Modules) (line : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L),
      letI := line.toAlgebraicGeometry
      Scheme.Modules.IsAmple Y L ∧ Function.Bijective (fun j : ℤ => j • Y.picardClass L line) ∧
      Nonempty (A ≅ Stacks.SheafOfModules.schemeTensorPower Y L line m) ∧
      ((m = 4 ∧ ∃ e : Y ≅ AlgebraicGeometry.Proj (polyGrading K 3),
        e.hom ≫ projToSpecCoeff K 3 = f ∧
        Nonempty ((Scheme.Modules.pullback e.hom).obj (twistingSheaf (polyGrading K 3) 1) ≅ L)) ∨
       (m = 3 ∧ ∃ F : polyGrading K 4 2, (F : MvPolynomial (Fin 5) K) ≠ 0 ∧
        let D := ExpandedQuadricThreefoldIdeal K F
        Smooth (D.subschemeι ≫ projToSpecCoeff K 4) ∧
        ∃ e : Y ≅ D.subscheme, e.hom ≫ D.subschemeι ≫ projToSpecCoeff K 4 = f ∧
          Nonempty ((Scheme.Modules.pullback (e.hom ≫ D.subschemeι)).obj
            (twistingSheaf (polyGrading K 4) 1) ≅ L)))

def ExpandedRankOneHighIndexPackage : Prop :=
  ExpandedRankOneHighIndexRecognition.{u} ∧
  ExpandedProjectiveThreeSpaceInvariantsStatement.{u} ∧ ExpandedProjectiveThreeSpaceExistenceStatement.{u} ∧
  ExpandedSmoothQuadricThreefoldStatement.{u} ∧ ExpandedSmoothQuadricThreefoldExistenceStatement.{u}

example : RankOneReductionStatement.{u} = ExpandedRankOneReduction.{u} := rfl
example : RankOneHighIndexRecognitionStatement.{u} = ExpandedRankOneHighIndexRecognition.{u} := rfl
example : RankOneHighIndexPackage.{u} = ExpandedRankOneHighIndexPackage.{u} := rfl

end Audit
end FanoThreefolds.PanelG
