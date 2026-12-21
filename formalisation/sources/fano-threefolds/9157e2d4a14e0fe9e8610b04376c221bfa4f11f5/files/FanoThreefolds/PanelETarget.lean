import FanoThreefolds.PanelGRankOneTarget
import FanoThreefolds.QuarticAuxiliaryPicard
import FanoThreefolds.GenerationProposal
import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.FunctionFieldDegree

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds.PanelE

/-- Numerical genus of the primitive anticanonical bundle on the original threefold. -/
def GenusNumericsStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3),
    let A := sheafDual (canonicalBundle s)
    letI invA : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
    let a := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 invA
    Scheme.Modules.IsAmple X A → MMP.Mori.picardNumber s = 1 →
    IsGreatest {n : ℤ | 0 < n ∧ ∃ B : X.picardGroup, X.picardClass A a = n • B} 1 →
    Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass A a)) ∧
    FiniteDimensional k (globalSectionsOverField k s A) ∧
    (∀ q : ℕ, 0 < q → Subsingleton (cohomologyOverField k s A q)) ∧
    ∃ g : ℤ, 2 ≤ g ∧ selfIntersectionNumber k s (𝟙 X) 3 dim.le A = 2 * g - 2 ∧
      (Module.finrank k (globalSectionsOverField k s A) : ℤ) = g + 2

/-- Generation by actual sections at every scheme point. -/
def AnticanonicalGlobalGenerationStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3),
    let A := sheafDual (canonicalBundle s)
    letI invA : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
    let a := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 invA
    Scheme.Modules.IsAmple X A → MMP.Mori.picardNumber s = 1 →
    IsGreatest {n : ℤ | 0 < n ∧ ∃ B : X.picardGroup, X.picardClass A a = n • B} 1 →
    Stacks.ProjectiveFromSections.GeneratesStalks (id : Γ(A, ⊤) → Γ(A, ⊤))

/-- The complete anticanonical system, with hyperplane sheaf and structure map on the
supplied threefold. The cover degree is the function-field degree onto its equation image. -/
def AnticanonicalMapStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3),
    let A := sheafDual (canonicalBundle s)
    letI invA : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
    let a := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 invA
    Scheme.Modules.IsAmple X A → MMP.Mori.picardNumber s = 1 →
    IsGreatest {n : ℤ | 0 < n ∧ ∃ B : X.picardGroup, X.picardClass A a = n • B} 1 →
    ∃ (m : ℕ) (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k m)),
      Module.finrank k (globalSectionsOverField k s A) = m + 1 ∧ IsFinite j ∧
      j ≫ projToSpecCoeff k m = s ∧
      Nonempty ((Scheme.Modules.pullback j).obj (twistingSheaf (polyGrading k m) 1) ≅ A) ∧
      Function.Bijective (pullbackSectionTop j (twistingSheaf (polyGrading k m) 1)) ∧
      (IsClosedImmersion j ∨
        ∃ (_ : IsIntegral X) (_ : IsIntegral j.ker.subscheme) (p : X ⟶ j.ker.subscheme)
          (_ : IsFinite p) (_ : IsDominant p), p ≫ j.ker.subschemeι = j ∧
            Function.Surjective p ∧ degreeOver p = 2)

/-- Invariants of the supplied smooth quartic, on its original source scheme. -/
def QuarticThreefoldConclusion {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 4)) : Prop :=
  let s := j ≫ projToSpecCoeff k 4
  let H := restrictedTwist j 1
  let w := canonicalBundle s
  let A := sheafDual w
  IsProjectiveVariety k s ∧ Smooth s ∧ IsIntegral X ∧
    ∃ (hd : topologicalKrullDim X = 3) (_hp : IsProper s)
      (_hH : Stacks.Ample.IsInvertibleModule X H)
      (_hw : Stacks.Ample.IsInvertibleModule X w) (hA : Stacks.Ample.IsInvertibleModule X A),
      Nonempty (w ≅ restrictedTwist j (-1)) ∧ Nonempty (A ≅ H) ∧
      Scheme.Modules.IsAmple X H ∧ Scheme.Modules.IsAmple X A ∧
      selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 4 ∧
      selfIntersectionNumber k s (𝟙 X) 3 hd.le A = 4 ∧
      ∃ h : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H,
        Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H h)) ∧
        MMP.Mori.picardNumber s = 1 ∧
        IsGreatest {n : ℤ | 0 < n ∧ ∃ c : X.picardGroup, X.picardClass A
          ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 hA) = n • c} 1

def SmoothQuarticThreefoldStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 4)) [IsClosedImmersion j]
    (F : polyGrading k 4 4), (F : MvPolynomial (Fin 5) k) ≠ 0 →
    j.ker = quarticAuxiliaryIdeal F → Smooth (j ≫ projToSpecCoeff k 4) →
    QuarticThreefoldConclusion j

def SmoothQuarticThreefoldExistenceStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k],
    ∃ F : polyGrading k 4 4,
      (F : MvPolynomial (Fin 5) k) = ∑ i : Fin 5, MvPolynomial.X i ^ 4 ∧
      (F : MvPolynomial (Fin 5) k) ≠ 0 ∧
      let D := quarticAuxiliaryIdeal F
      Nonempty D.subscheme ∧ Smooth (D.subschemeι ≫ projToSpecCoeff k 4)

namespace Audit

def ExpandedGenusNumerics : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (Y : Scheme.{u})
    (f : Y ⟶ Spec (.of K)) [IsProjectiveVariety K f] [Smooth f]
    (hd : topologicalKrullDim Y = 3),
    let L : Y.Modules := Stacks.SheafOfModules.dualSheaf Y.presheaf Y.ringCatSheaf.2
      (Scheme.Hom.relativeDifferentialForms f 3)
    letI line : Stacks.Ample.IsInvertibleModule Y L := PanelG.threefoldAnticanonicalInvertible f hd
    let a := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).2 line
    Scheme.Modules.IsAmple Y L →
    (Module.rank ℝ (MMP.Mori.OneCycle ℝ f ⧸ MMP.Mori.OneCycle.numericallyTrivial f)).toENat = 1 →
    IsGreatest {m : ℤ | 0 < m ∧ ∃ c : Y.picardGroup, Y.picardClass L a = m • c} 1 →
    let V := (ModuleCat.restrictScalars
      ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appLE ⊤ ⊤ (by simp)).hom).obj
      ((_root_.SheafOfModules.evaluation Y.ringCatSheaf (op (⊤ : Y.Opens))).obj L)
    Function.Bijective (fun n : ℤ => n • Y.picardClass L a) ∧ FiniteDimensional K V ∧
    (∀ i : ℕ, 0 < i → Subsingleton (cohomologyOverField K f L i)) ∧
    ∃ genus : ℤ, 2 ≤ genus ∧
      intersectionNumber K f (𝟙 Y) 3 hd.le (fun _ : Fin 3 => L) = 2 * genus - 2 ∧
      (Module.finrank K V : ℤ) = genus + 2

def ExpandedGeneration : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (Y : Scheme.{u})
    (f : Y ⟶ Spec (.of K)) [IsProjectiveVariety K f] [Smooth f]
    (hd : topologicalKrullDim Y = 3),
    let L : Y.Modules := Stacks.SheafOfModules.dualSheaf Y.presheaf Y.ringCatSheaf.2
      (Scheme.Hom.relativeDifferentialForms f 3)
    letI line : Stacks.Ample.IsInvertibleModule Y L := PanelG.threefoldAnticanonicalInvertible f hd
    let a := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).2 line
    Scheme.Modules.IsAmple Y L →
    (Module.rank ℝ (MMP.Mori.OneCycle ℝ f ⧸ MMP.Mori.OneCycle.numericallyTrivial f)).toENat = 1 →
    IsGreatest {m : ℤ | 0 < m ∧ ∃ c : Y.picardGroup, Y.picardClass L a = m • c} 1 →
    ∀ (x : Y) (v : TopCat.Presheaf.stalk (C := Ab.{u}) L.presheaf x),
      ∃ (T : Finset (Γ(L, ⊤))) (c : Γ(L, ⊤) → Y.presheaf.stalk x),
        v = ∑ t ∈ T, c t • (L.presheaf.Γgerm x).hom t

def ExpandedMap : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (Y : Scheme.{u})
    (f : Y ⟶ Spec (.of K)) [IsProjectiveVariety K f] [Smooth f]
    (hd : topologicalKrullDim Y = 3),
    let L : Y.Modules := Stacks.SheafOfModules.dualSheaf Y.presheaf Y.ringCatSheaf.2
      (Scheme.Hom.relativeDifferentialForms f 3)
    letI line : Stacks.Ample.IsInvertibleModule Y L := PanelG.threefoldAnticanonicalInvertible f hd
    let a := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).2 line
    Scheme.Modules.IsAmple Y L →
    (Module.rank ℝ (MMP.Mori.OneCycle ℝ f ⧸ MMP.Mori.OneCycle.numericallyTrivial f)).toENat = 1 →
    IsGreatest {m : ℤ | 0 < m ∧ ∃ c : Y.picardGroup, Y.picardClass L a = m • c} 1 →
    ∃ (N : ℕ) (φ : Y ⟶ AlgebraicGeometry.Proj (polyGrading K N)),
      Module.finrank K (globalSectionsOverField K f L) = N + 1 ∧ IsFinite φ ∧
      φ ≫ projToSpecCoeff K N = f ∧
      Nonempty ((Scheme.Modules.pullback φ).obj (twistingSheaf (polyGrading K N) 1) ≅ L) ∧
      Function.Bijective (pullbackSectionTop φ (twistingSheaf (polyGrading K N) 1)) ∧
      (IsClosedImmersion φ ∨
        ∃ (_ : IsIntegral Y) (_ : IsIntegral φ.ker.subscheme) (π : Y ⟶ φ.ker.subscheme)
          (_ : IsFinite π) (_ : IsDominant π), π ≫ φ.ker.subschemeι = φ ∧
            Function.Surjective π ∧
            (letI := (dominantFunctionFieldMap π).toAlgebra
             Module.finrank φ.ker.subscheme.functionField Y.functionField) = 2)

noncomputable def ExpandedQuarticIdeal {K : Type u} [Field K] (Q : polyGrading K 4 4) :
    (AlgebraicGeometry.Proj (polyGrading K 4)).IdealSheafData :=
  letI := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf
    (polyGrading K 4) (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading K 4) (4 : ℤ)
  zeroScheme _ (twistingSheaf (polyGrading K 4) 4) (degreeSection (polyGrading K 4) 4 Q)

def ExpandedQuarticConclusion {K : Type u} [Field K] {Y : Scheme.{u}}
    (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading K 4)) : Prop :=
  let f := i ≫ projToSpecCoeff K 4
  let L := (Scheme.Modules.pullback i).obj (twistingSheaf (polyGrading K 4) 1)
  let W := Scheme.Hom.relativeDifferentialForms f 3
  let B := Stacks.SheafOfModules.dualSheaf Y.presheaf Y.ringCatSheaf.2 W
  IsProjectiveVariety K f ∧ Smooth f ∧ IsIntegral Y ∧
    ∃ (dim : topologicalKrullDim Y = 3) (_ : IsProper f)
      (_ : Stacks.Ample.IsInvertibleModule Y L)
      (_ : Stacks.Ample.IsInvertibleModule Y W) (inv : Stacks.Ample.IsInvertibleModule Y B),
      Nonempty (W ≅ (Scheme.Modules.pullback i).obj (twistingSheaf (polyGrading K 4) (-1))) ∧
      Nonempty (B ≅ L) ∧ Scheme.Modules.IsAmple Y L ∧ Scheme.Modules.IsAmple Y B ∧
      intersectionNumber K f (𝟙 Y) 3 dim.le (fun _ : Fin 3 => L) = 4 ∧
      intersectionNumber K f (𝟙 Y) 3 dim.le (fun _ : Fin 3 => B) = 4 ∧
      ∃ h : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L,
        Function.Bijective (fun m : ℤ => m • Y.picardClass L h) ∧
        (Module.rank ℝ (MMP.Mori.OneCycle ℝ f ⧸ MMP.Mori.OneCycle.numericallyTrivial f)).toENat = 1 ∧
        IsGreatest {r : ℤ | 0 < r ∧ ∃ T : Y.picardGroup, Y.picardClass B
          ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ B).2 inv) = r • T} 1

def ExpandedSmoothQuartic : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (Y : Scheme.{u})
    (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading K 4)) [IsClosedImmersion i]
    (Q : polyGrading K 4 4), Q.val ≠ 0 → i.ker = ExpandedQuarticIdeal Q →
    Smooth (i ≫ projToSpecCoeff K 4) → ExpandedQuarticConclusion i

def ExpandedQuarticExistence : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K], ∃ Q : polyGrading K 4 4,
    Q.val = ∑ i : Fin 5, (MvPolynomial.X i : MvPolynomial (Fin 5) K) ^ 4 ∧ Q.val ≠ 0 ∧
    let D := ExpandedQuarticIdeal Q
    Nonempty D.subscheme ∧ Smooth (D.subschemeι ≫ projToSpecCoeff K 4)

example : GenusNumericsStatement.{u} = ExpandedGenusNumerics.{u} := rfl
example : AnticanonicalGlobalGenerationStatement.{u} = ExpandedGeneration.{u} := rfl
example : AnticanonicalMapStatement.{u} = ExpandedMap.{u} := rfl
example : @QuarticThreefoldConclusion.{u} = @ExpandedQuarticConclusion.{u} := rfl
example : SmoothQuarticThreefoldStatement.{u} = ExpandedSmoothQuartic.{u} := rfl
example : SmoothQuarticThreefoldExistenceStatement.{u} = ExpandedQuarticExistence.{u} := rfl

end Audit
end FanoThreefolds.PanelE
