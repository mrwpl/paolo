import FanoThreefolds.PanelETarget

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)

universe u

namespace FanoThreefolds.PanelE

/-- Two independent sections on the supplied threefold, with the dimensions of both
cuts, their regularity and surjectivity of restriction to the actual curve. -/
def AnticanonicalRegularPairStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3),
    let A := sheafDual (canonicalBundle s)
    letI invA : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
    let a := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 invA
    Scheme.Modules.IsAmple X A → MMP.Mori.picardNumber s = 1 →
    IsGreatest {n : ℤ | 0 < n ∧ ∃ B : X.picardGroup, X.picardClass A a = n • B} 1 →
    ∃ (t : A.sections) (b : globalSectionsOverField k s A),
      t.eval (op ⊤) ≠ 0 ∧
      b ∉ Submodule.span k {show globalSectionsOverField k s A from t.eval (op ⊤)} ∧
      IsRegularSection _ _ t ∧
      let D := zeroScheme X A (t.eval (op ⊤))
      let i := D.subschemeι
      let G := (Scheme.Modules.pullback i).obj A
      letI := isInvertible_pullbackObj i A
      let z := Stacks.SheafOfModules.sectionsOfTop G (pullbackGlobalSections i A b)
      let C := zeroScheme D.subscheme G (z.eval (op ⊤))
      let j := C.subschemeι
      let L := (Scheme.Modules.pullback j).obj G
      IsIntegral D.subscheme ∧ topologicalKrullDim D.subscheme = 2 ∧ IsRegularSection _ _ z ∧
      topologicalKrullDim C.subscheme = 1 ∧ Function.Surjective (pullbackSectionTop (j ≫ i) A) ∧
      Module.finrank k (globalSectionsOverField k (j ≫ i ≫ s) L) + 2 =
        Module.finrank k (globalSectionsOverField k s A)

/-- Once the actual stalks are generated, the complete system gives a finite map. -/
def AnticanonicalFiniteMapOfGenerationStatement : Prop :=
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
      Function.Bijective (pullbackSectionTop j (twistingSheaf (polyGrading k m) 1))

namespace Audit

def ExpandedRegularPair : Prop :=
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
    ∃ (v : L.sections) (w : globalSectionsOverField K f L),
      v.eval (op ⊤) ≠ 0 ∧
      w ∉ Submodule.span K {show globalSectionsOverField K f L from v.eval (op ⊤)} ∧
      IsRegularSection Y.sheaf.obj Y.ringCatSheaf.property v ∧
      let S := zeroScheme Y L (v.eval (op ⊤))
      let i := S.subschemeι
      let M := (Scheme.Modules.pullback i).obj L
      letI := isInvertible_pullbackObj i L
      let v' := Stacks.SheafOfModules.sectionsOfTop M (pullbackGlobalSections i L w)
      let C := zeroScheme S.subscheme M (v'.eval (op ⊤))
      let j := C.subschemeι
      IsIntegral S.subscheme ∧ topologicalKrullDim S.subscheme = 2 ∧
      IsRegularSection S.subscheme.sheaf.obj S.subscheme.ringCatSheaf.property v' ∧
      topologicalKrullDim C.subscheme = 1 ∧ Function.Surjective (pullbackSectionTop (j ≫ i) L) ∧
      Module.finrank K (globalSectionsOverField K (j ≫ i ≫ f) ((Scheme.Modules.pullback j).obj M)) + 2 =
        Module.finrank K (globalSectionsOverField K f L)

def ExpandedFiniteMapOfGeneration : Prop :=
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
      Function.Bijective (pullbackSectionTop φ (twistingSheaf (polyGrading K N) 1))

example : AnticanonicalRegularPairStatement.{u} = ExpandedRegularPair.{u} := rfl
example : AnticanonicalFiniteMapOfGenerationStatement.{u} = ExpandedFiniteMapOfGeneration.{u} := rfl

end Audit
end FanoThreefolds.PanelE
