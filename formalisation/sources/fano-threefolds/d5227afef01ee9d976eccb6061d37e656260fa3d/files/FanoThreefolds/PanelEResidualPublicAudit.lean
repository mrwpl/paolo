import FanoThreefolds

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace Stacks.Duality
open Stacks.Ample (tensorPowModule tensorPowModuleZeroIso tensorPowModuleOneIso)
open Stacks.NonvanishingOpen (nonvanishingOpen)
open Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections (globalSectionsModule morphismOfGeneratingSections)
open MMP.Threefold.Bridges (systemSection)

universe u
namespace FanoThreefolds.PanelE.Audit
attribute [local instance] recognitionDivisorInvertible globalSectionsModule ModuleCat.hasDerivedCategory
  _root_.SheafOfModules.hasDerivedCategory AlgebraicGeometry.Scheme.Modules.hasDerivedCategory
@[instance_reducible] noncomputable local instance (Y : Scheme.{u}) : MonoidalCategory Y.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal Y.sheaf.obj Y.ringCatSheaf.property
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

-- Literal full-type ascription for anticanonicalMember_dualizingComplex.
example : ∀ {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [v : IsProjectiveVariety k s] [Smooth s] (dim : topologicalKrullDim X = 3)
    (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A] (anti : A ≅ sheafDual (canonicalBundle s))
    (t : A.sections) (reg : IsRegularSection _ _ t),
    let S := zeroScheme X A (t.eval (op ⊤))
    letI : IsProper (S.subschemeι ≫ s) := properCutProjection s S
    letI : QuasiSeparated (S.subschemeι ≫ s) :=
      @AlgebraicGeometry.IsSeparated.instQuasiSeparated _ _ _ (properCutProjection s S).toIsSeparated
    Nonempty ((dualizingComplexOverField (S.subschemeι ≫ s)).obj ≅
      (DerivedCategory.singleFunctor S.subscheme.Modules (-2)).obj (SheafOfModules.unit S.subscheme.ringCatSheaf)) :=
  @FanoThreefolds.PanelE.anticanonicalMember_dualizingComplex

-- Literal full-type ascription for residualMember_dualizingSheaf.
example : ∀ {k : Type u} [Field k] {S : Scheme.{u}}
    (p : S ⟶ Spec (.of k)) [IsProper p]
    (norm : (dualizingComplexOverField p).obj ≅
      (DerivedCategory.singleFunctor S.Modules (-2)).obj (SheafOfModules.unit S.ringCatSheaf))
    (M : S.Modules) [Stacks.Ample.IsInvertibleModule S M] (z : M.sections)
    (reg : IsRegularSection _ _ z),
    let j := (zeroScheme S M (z.eval (op ⊤))).subschemeι
    Nonempty (dualizingSheafOverField (j ≫ p) ≅ (Scheme.Modules.pullback j).obj M) :=
  @FanoThreefolds.PanelE.residualMember_dualizingSheaf

-- Literal full-type ascription for residualMember_selfIntersection.
example : ∀ {k : Type u} [Field k] [IsAlgClosed k] {S : Scheme.{u}}
    [IsIntegral S] (p : S ⟶ Spec (.of k)) [IsProper p] (dim : topologicalKrullDim S = 2)
    (norm : (dualizingComplexOverField p).obj ≅
      (DerivedCategory.singleFunctor S.Modules (-2)).obj (SheafOfModules.unit S.ringCatSheaf))
    (van : Subsingleton (cohomologyOverField k p (SheafOfModules.unit S.ringCatSheaf) 1))
    (M : S.Modules) [Stacks.Ample.IsInvertibleModule S M] (z : M.sections) (reg : IsRegularSection _ _ z),
    let C := zeroScheme S M (z.eval (op ⊤))
    let q := C.subschemeι ≫ p
    topologicalKrullDim C.subscheme = 1 →
    Module.finrank k (cohomologyOverField k q (SheafOfModules.unit C.subscheme.ringCatSheaf) 0) = 1 →
    selfIntersectionNumber k p (𝟙 S) 2 dim.le M =
      2 * (Module.finrank k (globalSectionsOverField k p M) : ℤ) - 4 :=
  @FanoThreefolds.PanelE.residualMember_selfIntersection

-- Literal full-type ascription for integralMember_nonnegative_on_curves.
example : ∀ {k : Type u} [Field k] {S : Scheme.{u}}
    (p : S ⟶ Spec (.of k)) [IsProper p] (d : topologicalKrullDim S = 2)
    (M : S.Modules) [Stacks.Ample.IsInvertibleModule S M] (z : M.sections)
    (reg : IsRegularSection _ _ z) (nonneg : 0 ≤ selfIntersectionNumber k p (𝟙 S) 2 d.le M),
    let C := zeroScheme S M (z.eval (op ⊤))
    IsIntegral C.subscheme → topologicalKrullDim C.subscheme = 1 →
    ∀ P : S.IdealSheafData, IsIntegral P.subscheme → ∀ dimP : topologicalKrullDim P.subscheme = 1,
      0 ≤ intersectionNumber k p P.subschemeι 1 dimP.le (fun _ => M) :=
  @FanoThreefolds.PanelE.integralMember_nonnegative_on_curves

-- Literal full-type ascription for residual_square_lt_of_effective_difference.
example : ∀ {k : Type u} [Field k] {S : Scheme.{u}} [IsIntegral S]
    (p : S ⟶ Spec (.of k)) [IsProper p] (d : topologicalKrullDim S = 2)
    (G M : S.Modules) [gi : Stacks.Ample.IsInvertibleModule S G] [mi : Stacks.Ample.IsInvertibleModule S M]
    (amp : Scheme.Modules.IsAmple S G) (B : S.IdealSheafData)
    [eff : Stacks.Divisors.IsEffectiveCartierDivisor B] (support : (B.support : Set S).Nonempty)
    (e : M ⊗ Stacks.Divisors.divisorSheaf B ≅ G)
    (nef : ∀ P : S.IdealSheafData, IsIntegral P.subscheme → ∀ dimP : topologicalKrullDim P.subscheme = 1,
      0 ≤ intersectionNumber k p P.subschemeι 1 dimP.le (fun _ => M)),
    selfIntersectionNumber k p (𝟙 S) 2 d.le M < selfIntersectionNumber k p (𝟙 S) 2 d.le G :=
  @FanoThreefolds.PanelE.residual_square_lt_of_effective_difference

-- Literal full-type ascription for anticanonicalMember_square_and_irregularity.
example : ∀ {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (d : topologicalKrullDim X = 3) (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    (anti : A ≅ sheafDual (canonicalBundle s)) (amp : Scheme.Modules.IsAmple X A)
    (t : A.sections) (reg : IsRegularSection _ _ t),
    let S := zeroScheme X A (t.eval (op ⊤))
    let p := S.subschemeι ≫ s
    let G := (Scheme.Modules.pullback S.subschemeι).obj A
    letI := isInvertible_pullbackObj S.subschemeι A
    ∀ dS : topologicalKrullDim S.subscheme = 2,
      selfIntersectionNumber k p (𝟙 S.subscheme) 2 dS.le G =
        2 * (Module.finrank k (globalSectionsOverField k p G) : ℤ) - 4 ∧
      Subsingleton (cohomologyOverField k p (SheafOfModules.unit S.subscheme.ringCatSheaf) 1) :=
  @FanoThreefolds.PanelE.anticanonicalMember_square_and_irregularity

-- Literal full-type ascription for anticanonicalGeneration_of_integralResidualMember.
example : ∀ {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (d : topologicalKrullDim X = 3) (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    (anti : A ≅ sheafDual (canonicalBundle s)) (amp : Scheme.Modules.IsAmple X A)
    (t : A.sections) (reg : IsRegularSection _ _ t),
    let S := zeroScheme X A (t.eval (op ⊤))
    let G := (Scheme.Modules.pullback S.subschemeι).obj A
    letI := isInvertible_pullbackObj S.subschemeι A
    ∀ [IsIntegral S.subscheme] (B : S.subscheme.IdealSheafData) [Stacks.Divisors.IsEffectiveCartierDivisor B]
      (M : S.subscheme.Modules) [Stacks.Ample.IsInvertibleModule S.subscheme M]
      (e : M ⊗ Stacks.Divisors.divisorSheaf B ≅ G), fixedCompleteBaseIdeal G ≤ B →
      ∀ a : Γ(M,⊤), a ≠ 0 → IsIntegral (zeroScheme S.subscheme M a).subscheme →
        B = ⊤ ∧ Stacks.ProjectiveFromSections.GeneratesStalks (id : Γ(A,⊤) → Γ(A,⊤)) :=
  @FanoThreefolds.PanelE.anticanonicalGeneration_of_integralResidualMember

-- Literal full-type ascription for exists_integralResidualMember_of_surfaceImage.
example : ∀ {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {S : Scheme.{u}}
    [S.Over (Spec (.of k))] [IsVariety k (S ↘ Spec (.of k))]
    (ds : topologicalKrullDim S = 2) (cm : IsCohenMacaulay S)
    (M : S.Modules) [Stacks.Ample.IsInvertibleModule S M] {n : ℕ}
    (v : Fin (n+1) → Γ(M,⊤)) (U : S.Opens) (openNe : (U : Set S).Nonempty)
    (outside : ∀ x : S, x ∉ U → IsClosed ({x} : Set S)),
    letI : U.toScheme.Over (Spec (.of k)) := ⟨U.ι ≫ S ↘ Spec (.of k)⟩
    let L := (Scheme.Modules.pullback U.ι).obj M
    letI := isInvertible_pullbackObj U.ι M
    let b i := pullbackGlobalSections U.ι M (v i)
    ∀ free : ⨆ c : Fin (n+1) → k, nonvanishingOpen U.toScheme L (systemSection b c) = ⊤,
      2 ≤ topologicalKrullDim (Set.range
        (morphismOfGeneratingSections k (Fin (n+1) → k) L (systemSection b) free)) →
      ∃ c : Fin (n+1) → k, systemSection v c ≠ 0 ∧ IsIntegral (zeroScheme S M (systemSection v c)).subscheme :=
  @FanoThreefolds.PanelE.exists_integralResidualMember_of_surfaceImage

-- Actual germs on X, the original ideal of all sections, and the third differential forms.
example {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] {Y : Scheme.{u}}
    (q : Y ⟶ Spec (.of K)) [IsProjectiveVariety K q] [Smooth q] (dim : topologicalKrullDim Y = 3)
    (L : Y.Modules) [Stacks.Ample.IsInvertibleModule Y L]
    (canonical : L ≅ Stacks.SheafOfModules.dualSheaf Y.presheaf Y.ringCatSheaf.2
      (Scheme.Hom.relativeDifferentialForms q 3)) (ample : Scheme.Modules.IsAmple Y L)
    (a : L.sections) (regular : IsRegularSection Y.sheaf.obj Y.ringCatSheaf.property a) :
    let T := zeroScheme Y L (a.eval (op ⊤))
    let P := (Scheme.Modules.pullback T.subschemeι).obj L
    letI := isInvertible_pullbackObj T.subschemeι L
    ∀ [IsIntegral T.subscheme] (B : T.subscheme.IdealSheafData) [Stacks.Divisors.IsEffectiveCartierDivisor B]
      (N : T.subscheme.Modules) [Stacks.Ample.IsInvertibleModule T.subscheme N],
      (N ⊗ Stacks.Divisors.divisorSheaf B ≅ P) →
      (⨆ v : Γ(P,⊤), zeroScheme T.subscheme P v) ≤ B →
      ∀ b : Γ(N,⊤), b ≠ 0 → IsIntegral (zeroScheme T.subscheme N b).subscheme →
        B = ⊤ ∧ ∀ (x : Y) (v : TopCat.Presheaf.stalk (C := Ab.{u}) L.presheaf x),
          ∃ (F : Finset (Γ(L,⊤))) (c : Γ(L,⊤) → Y.presheaf.stalk x),
            v = ∑ w ∈ F, c w • (L.presheaf.Γgerm x).hom w :=
  anticanonicalGeneration_of_integralResidualMember q dim L canonical ample a regular

-- Compare squares with the repeated input to the conventional numerical intersection pairing.
example {K : Type u} [Field K] {Y : Scheme.{u}} [IsIntegral Y] (q : Y ⟶ Spec (.of K))
    [IsProper q] (dim : topologicalKrullDim Y = 2)
    (P N : Y.Modules) [Stacks.Ample.IsInvertibleModule Y P] [Stacks.Ample.IsInvertibleModule Y N]
    (ample : Scheme.Modules.IsAmple Y P) (B : Y.IdealSheafData) [Stacks.Divisors.IsEffectiveCartierDivisor B]
    (nonempty : (B.support : Set Y).Nonempty) (line : N ⊗ Stacks.Divisors.divisorSheaf B ≅ P)
    (nef : ∀ Z : Y.IdealSheafData, IsIntegral Z.subscheme → ∀ e : topologicalKrullDim Z.subscheme = 1,
      0 ≤ intersectionNumber K q Z.subschemeι 1 e.le (fun _ => N)) :
    intersectionNumber K q (𝟙 Y) 2 dim.le (fun _ => N) < intersectionNumber K q (𝟙 Y) 2 dim.le (fun _ => P) :=
  residual_square_lt_of_effective_difference q dim P N ample B nonempty line nef


end FanoThreefolds.PanelE.Audit

#check FanoThreefolds.PanelE.anticanonicalMember_dualizingComplex
#print axioms FanoThreefolds.PanelE.anticanonicalMember_dualizingComplex
#check FanoThreefolds.PanelE.residualMember_dualizingSheaf
#print axioms FanoThreefolds.PanelE.residualMember_dualizingSheaf
#check FanoThreefolds.PanelE.residualMember_selfIntersection
#print axioms FanoThreefolds.PanelE.residualMember_selfIntersection
#check FanoThreefolds.PanelE.integralMember_nonnegative_on_curves
#print axioms FanoThreefolds.PanelE.integralMember_nonnegative_on_curves
#check FanoThreefolds.PanelE.residual_square_lt_of_effective_difference
#print axioms FanoThreefolds.PanelE.residual_square_lt_of_effective_difference
#check FanoThreefolds.PanelE.anticanonicalMember_square_and_irregularity
#print axioms FanoThreefolds.PanelE.anticanonicalMember_square_and_irregularity
#check FanoThreefolds.PanelE.anticanonicalGeneration_of_integralResidualMember
#print axioms FanoThreefolds.PanelE.anticanonicalGeneration_of_integralResidualMember
#check FanoThreefolds.PanelE.exists_integralResidualMember_of_surfaceImage
#print axioms FanoThreefolds.PanelE.exists_integralResidualMember_of_surfaceImage
