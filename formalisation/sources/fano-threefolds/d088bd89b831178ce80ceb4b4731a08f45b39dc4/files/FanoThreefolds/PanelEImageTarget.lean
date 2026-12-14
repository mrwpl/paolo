import FanoThreefolds.PanelEBoundaryTarget

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)

universe u

namespace FanoThreefolds.PanelE

/-- If the actual anticanonical stalks are generated, the finite complete system has
function-field degree one or two onto its scheme-theoretic image. -/
def AnticanonicalImageDegreeOfGenerationStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3),
    let A := sheafDual (canonicalBundle s)
    letI invA : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
    let a := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 invA
    Scheme.Modules.IsAmple X A → MMP.Mori.picardNumber s = 1 →
    IsGreatest {n : ℤ | 0 < n ∧ ∃ B : X.picardGroup, X.picardClass A a = n • B} 1 →
    Stacks.ProjectiveFromSections.GeneratesStalks (id : Γ(A, ⊤) → Γ(A, ⊤)) →
    ∃ (m : ℕ) (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k m)),
      Module.finrank k (globalSectionsOverField k s A) = m + 1 ∧ IsFinite j ∧
      j ≫ projToSpecCoeff k m = s ∧
      Nonempty ((Scheme.Modules.pullback j).obj (twistingSheaf (polyGrading k m) 1) ≅ A) ∧
      Function.Bijective (pullbackSectionTop j (twistingSheaf (polyGrading k m) 1)) ∧
      ∃ (_ : IsIntegral X) (_ : IsIntegral j.ker.subscheme) (p : X ⟶ j.ker.subscheme)
        (_ : IsFinite p) (_ : IsDominant p), p ≫ j.ker.subschemeι = j ∧
          Function.Surjective p ∧ (degreeOver p = 1 ∨ degreeOver p = 2)

namespace Audit

def ExpandedImageDegreeOfGeneration : Prop :=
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
    (∀ (x : Y) (v : TopCat.Presheaf.stalk (C := Ab.{u}) L.presheaf x),
      ∃ (T : Finset (Γ(L, ⊤))) (c : Γ(L, ⊤) → Y.presheaf.stalk x),
        v = ∑ t ∈ T, c t • (L.presheaf.Γgerm x).hom t) →
    ∃ (N : ℕ) (φ : Y ⟶ AlgebraicGeometry.Proj (polyGrading K N)),
      Module.finrank K (globalSectionsOverField K f L) = N + 1 ∧ IsFinite φ ∧
      φ ≫ projToSpecCoeff K N = f ∧
      Nonempty ((Scheme.Modules.pullback φ).obj (twistingSheaf (polyGrading K N) 1) ≅ L) ∧
      Function.Bijective (pullbackSectionTop φ (twistingSheaf (polyGrading K N) 1)) ∧
      ∃ (_ : IsIntegral Y) (_ : IsIntegral φ.ker.subscheme) (π : Y ⟶ φ.ker.subscheme)
        (_ : IsFinite π) (_ : IsDominant π), π ≫ φ.ker.subschemeι = φ ∧
          Function.Surjective π ∧
          (letI := (dominantFunctionFieldMap π).toAlgebra
           Module.finrank φ.ker.subscheme.functionField Y.functionField = 1 ∨
             Module.finrank φ.ker.subscheme.functionField Y.functionField = 2)

example : AnticanonicalImageDegreeOfGenerationStatement.{u} = ExpandedImageDegreeOfGeneration.{u} := rfl

end Audit
end FanoThreefolds.PanelE
