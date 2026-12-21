import FanoThreefolds.NativeSharedGeometryTarget

/-! Literal statement for a separate type check. Its clauses expose the actual
intersection pairings, restriction maps, conormal determinants, numerical quotient,
kernels, stalk germs and function-field degree. The map, cut and linear formulas
follow the independent expansions in the accepted component audits. -/

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open Stacks.SheafOfModules.Invertible (tensorPower)
open MMP.Mori (ProperCurve NumericalCurveClasses)
open scoped BigOperators

universe u v w i j
namespace FanoThreefolds.PanelG.SharedGeometry
open FanoThreefolds.PanelG.RegularCut

attribute [local instance] recognitionDivisorInvertible MvPolynomial.gradedAlgebra
attribute [local instance] cutBaseInvertible cutTwistInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

@[instance_reducible] private noncomputable local instance auditTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.2

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2400000 in
def ExpandedSharedGeometryStatement : Prop :=
  (∀ {K : Type u} [Field K] {Y : Scheme.{u}} (p : Y ⟶ Spec (.of K)) [IsProper p]
    (m : ℕ) (h : topologicalKrullDim Y = (m : WithBot ℕ∞))
    (B : Y.Modules) [AlgebraicGeometry.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 B],
    ∃ P : Polynomial ℚ, P.degree ≤ (m : WithBot ℕ) ∧
      (∀ t : ℤ, P.eval (t : ℚ) =
        ((@eulerCharacteristic K _ Y p _ (Stacks.SheafOfModules.Invertible.tensorPower
          Y.presheaf Y.ringCatSheaf.2 B t)
          (AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible K p _) : ℤ) : ℚ)) ∧
      (intersectionNumber K p (𝟙 Y) m h.le (fun _ : Fin m => B) : ℚ) =
        (m.factorial : ℚ) * P.coeff m) ∧
  (∀ {K : Type u} [Field K] {Y : Scheme.{u}} (p : Y ⟶ Spec (.of K))
    [IsProjectiveVariety K p] [Smooth p], topologicalKrullDim Y = 3 →
    ∀ [CharZero K] (B : Y.Modules) [Stacks.Ample.IsInvertibleModule Y B],
      Stacks.Ample.IsAmple Y B → ∀ {M : Y.Modules},
      (M ≅ Stacks.SheafOfModules.dualSheaf Y.presheaf Y.ringCatSheaf.2 B) →
        ∀ r : ℕ, r ≠ 3 → Subsingleton (cohomologyOverField K p M r)) ∧
  (∀ {K : Type u} [Field K] {Y : Scheme.{u}} (p : Y ⟶ Spec (.of K)) [IsProper p]
    (h : topologicalKrullDim Y = 1),
    Module.finrank K (cohomologyOverField K p (SheafOfModules.unit Y.ringCatSheaf) 0) = 1 →
    Module.finrank K (structureSheafCohomology p 1) = 1 →
    Nonempty (Stacks.Duality.dualizingSheafOverField p ≅ SheafOfModules.unit Y.ringCatSheaf) →
    ∀ (B : Y.Modules) [Stacks.Ample.IsInvertibleModule Y B], Scheme.Modules.IsAmple Y B →
      3 ≤ invertibleCurveDegree K p h.le B →
      ∀ (Z : Scheme.{u}) (r : Z ⟶ Y), IsClosedImmersion r →
        IsZeroDimensionalOfDegree (r ≫ p) 2 → Function.Surjective (pullbackSectionTop r B)) ∧
  (∀ {K : Type u} [Field K] {Y : Scheme.{u}} (p : Y ⟶ Spec (.of K)) [IsProper p]
    (B : Y.Modules) [b : Stacks.Ample.IsInvertibleModule Y B], MMP.Mori.ProperCurve p →
    Scheme.Modules.IsAmple Y B →
    Function.Surjective (fun n : ℤ => n • Y.picardClass B b) →
      Function.Bijective (MMP.Mori.NumericalCurveClasses.degree p B) ∧
      (Module.rank ℝ (MMP.Mori.OneCycle ℝ p ⧸ MMP.Mori.OneCycle.numericallyTrivial p)).toENat = 1) ∧
  ((∀ (S Y X : Scheme.{u}) (j : X ⟶ Y) [IsImmersion j] (p : Y ⟶ S) (c e : ℕ)
    [SmoothOfRelativeDimension (c + e) p] [SmoothOfRelativeDimension e (j ≫ p)],
    Nonempty ((Scheme.Modules.pullback j).obj (Scheme.Modules.exteriorPower (Scheme.Hom.relativeDifferentials p) ((c + e : ℕ) : ℤ)) ≅
      Scheme.Modules.exteriorPower (Stacks.Conormal.conormalSheaf j) (c : ℤ) ⊗ Scheme.Modules.exteriorPower (Scheme.Hom.relativeDifferentials (j ≫ p)) (e : ℤ))) ∧
  (∀ (Y : Scheme.{u}) (L M : Y.Modules) [Stacks.Ample.IsInvertibleModule Y L]
    [Stacks.Ample.IsInvertibleModule Y M] (t : L.sections),
    IsRegularSection Y.sheaf.obj Y.ringCatSheaf.property t → (M ⊗ L ≅ 𝟙_ Y.Modules) →
    let D := zeroScheme Y L (t.eval (op ⊤))
    Nonempty (Stacks.Conormal.conormalSheaf D.subschemeι ≅ (Scheme.Modules.pullback D.subschemeι).obj M)) ∧
  (∀ (k : Type u) [Field k] (Y Z : Scheme.{u}) (p : Y ⟶ Spec (.of k)) [IsProper p]
    (j : Z ⟶ Y) [IsClosedImmersion j] (n : ℕ) (hd : topologicalKrullDim Z ≤ (n+1 : ℕ))
    (L : Fin (n+1) → Y.Modules) [∀ a, Stacks.Ample.IsInvertibleModule Y (L a)],
    let B := (Scheme.Modules.pullback j).obj (L 0)
    letI : Stacks.Ample.IsInvertibleModule Z B := isInvertible_pullbackObj j (L 0)
    ∀ t : B.sections, IsRegularSection Z.sheaf.obj Z.ringCatSheaf.property t →
    let D := zeroScheme Z B (t.eval (op ⊤))
    ∃ h : topologicalKrullDim D.subscheme ≤ n,
      intersectionNumber k p j (n+1) hd L =
        intersectionNumber k p (D.subschemeι ≫ j) n h (fun a => L a.succ)) ∧
  (∀ (k : Type u) [Field k] (N c e : ℕ) (d : Fin c → ℕ) (F : ∀ i, polyGrading k N (d i))
    (X : Scheme.{u}) (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k N)) [IsClosedImmersion j]
    [SmoothOfRelativeDimension e (j ≫ projToSpecCoeff k N)],
    c + e = N → (∀ i, 0 < d i) →
    RingTheory.Sequence.IsRegular (MvPolynomial (Fin (N+1)) k)
      (List.ofFn fun i => (F i : MvPolynomial (Fin (N+1)) k)) →
    j.ker = ⨆ i, zeroScheme (AlgebraicGeometry.Proj (polyGrading k N)) (twistingSheaf (polyGrading k N) (d i : ℤ)) (degreeSection (polyGrading k N) (d i) (F i)) →
    Nonempty (Scheme.Modules.exteriorPower (Scheme.Hom.relativeDifferentials (j ≫ projToSpecCoeff k N)) (e : ℤ) ≅ (Scheme.Modules.pullback j).obj (twistingSheaf (polyGrading k N) ((∑ i, (d i : ℤ)) - ((N : ℤ)+1)))) ∧
      ∃ hd : topologicalKrullDim X ≤ e,
        selfIntersectionNumber k (j ≫ projToSpecCoeff k N) (𝟙 X) e hd ((Scheme.Modules.pullback j).obj (twistingSheaf (polyGrading k N) 1)) = ∏ i, (d i : ℤ))) ∧
  (∀ {T V : Scheme.{u}} (f : V ⟶ T) (m : ℕ) [SmoothOfRelativeDimension (1+m) f]
    (B N : V.Modules) [Stacks.Ample.IsInvertibleModule V B] [Stacks.Ample.IsInvertibleModule V N]
    (a : B.sections), IsRegularSection V.sheaf.obj V.ringCatSheaf.property a →
    (N ⊗ B ≅ 𝟙_ V.Modules) →
    let Z := zeroScheme V B (a.eval (op ⊤))
    ∀ [SmoothOfRelativeDimension m (Z.subschemeι ≫ f)],
      Nonempty ((Scheme.Modules.pullback Z.subschemeι).obj
        (Scheme.Modules.exteriorPower (Scheme.Hom.relativeDifferentials f) ((1+m : ℕ) : ℤ)) ≅
        (Scheme.Modules.pullback Z.subschemeι).obj N ⊗
          Scheme.Modules.exteriorPower (Scheme.Hom.relativeDifferentials (Z.subschemeι ≫ f)) (m : ℤ))) ∧
  (∀ {K : Type u} [Field K] (r : ℕ) (a : Fin r → ℕ) (P : ∀ t, polyGrading K (r+3) (a t))
    {Y : Scheme.{u}} (f : Y ⟶ AlgebraicGeometry.Proj (polyGrading K (r+3))) [IsClosedImmersion f]
    [SmoothOfRelativeDimension 3 (f ≫ projToSpecCoeff K (r+3))],
    (∀ t, 0 < a t) →
    RingTheory.Sequence.IsRegular (MvPolynomial (Fin (r+3+1)) K) (List.ofFn fun t => (P t).val) →
    f.ker = ⨆ t, zeroScheme (AlgebraicGeometry.Proj (polyGrading K (r+3)))
      (twistingSheaf (polyGrading K (r+3)) (a t : ℤ)) (degreeSection (polyGrading K (r+3)) (a t) (P t)) →
    Nonempty (Scheme.Hom.relativeDifferentialForms (f ≫ projToSpecCoeff K (r+3)) 3 ≅
      (Scheme.Modules.pullback f).obj
        (twistingSheaf (polyGrading K (r+3)) ((∑ t, (a t : ℤ)) - ((r:ℤ)+4)))) ∧
    ∃ h : topologicalKrullDim Y ≤ 3,
      intersectionNumber K (f ≫ projToSpecCoeff K (r+3)) (𝟙 Y) 3 h
        (fun _ : Fin 3 => (Scheme.Modules.pullback f).obj (twistingSheaf (polyGrading K (r+3)) 1)) =
        ∏ t, (a t : ℤ)) ∧
  (∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (Y : Scheme.{u})
    (f : Y ⟶ Spec (.of K)) [IsProjectiveVariety K f] [Smooth f]
    (h : topologicalKrullDim Y = 3),
    let L := Stacks.SheafOfModules.dualSheaf Y.presheaf Y.ringCatSheaf.2
      (Scheme.Hom.relativeDifferentialForms f 3)
    letI b : Stacks.Ample.IsInvertibleModule Y L := PanelG.threefoldAnticanonicalInvertible f h
    letI : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.property L :=
      (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).2 b
    Scheme.Modules.IsAmple Y L → ∀ n : ℕ, 0 < n →
      Subsingleton (cohomologyOverField K f (SheafOfModules.unit Y.ringCatSheaf) n)) ∧
  (∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (Y : Scheme.{u})
    (f : Y ⟶ Spec (.of K)) [IsProjectiveVariety K f] [Smooth f]
    (h : topologicalKrullDim Y = 3),
    let L := Stacks.SheafOfModules.dualSheaf Y.presheaf Y.ringCatSheaf.2
      (Scheme.Hom.relativeDifferentialForms f 3)
    letI : Stacks.Ample.IsInvertibleModule Y L := PanelG.threefoldAnticanonicalInvertible f h
    Scheme.Modules.IsAmple Y L →
    (Module.rank ℝ (MMP.Mori.OneCycle ℝ f ⧸ MMP.Mori.OneCycle.numericallyTrivial f)).toENat = 1 →
    Nonempty (Y.picardGroup ≃+ ℤ) ∧
    (∀ m : ℤ, m ≠ 0 → Function.Injective (fun y : Y.picardGroup => m • y)) ∧
    ∃ e : Y.picardGroup ≃+ MMP.Mori.numericalDivisorGroup f,
      ∀ (B : Y.Modules) (b : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.property B),
        letI := b.toAlgebraicGeometry
        (e (Y.picardClass B b)).val = MMP.Mori.NumericalCurveClasses.degree f B) ∧
  ((∀ (K : Type u) [Field K] (A : Type v) [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    (C : Type w) [AddCommGroup C] [Module K C] [FiniteDimensional K C] (l : A →ₗ[K] C),
    Module.finrank K ↥(LinearMap.range l) + Module.finrank K ↥(LinearMap.ker l) = Module.finrank K A ∧
    Module.finrank K A - Module.finrank K C ≤ Module.finrank K ↥(LinearMap.ker l) ∧
    (Module.finrank K C < Module.finrank K A → ∃ a : A, a ≠ 0 ∧ l a = 0)) ∧
  (∀ (K : Type u) [Field K] [Infinite K] (A : Type v) [AddCommGroup A] [Module K A]
    (T : Type j) [Finite T] (S : T → Submodule K A),
    (∀ t : T, S t ≠ ⊤) → ∃ a : A, ∀ t : T, a ∉ S t) ∧
  (∀ (K : Type u) [Field K] [Infinite K] (A : Type v) [AddCommGroup A] [Module K A]
    (D : Submodule K A) (T : Type j) [Finite T] (S : T → Submodule K A),
    0 < Module.finrank K ↥D → (∀ t : T, ¬ D ≤ S t) →
    (∀ t : T, Submodule.comap D.subtype (S t) ≠ ⊤) ∧
    ∃ a : A, a ∈ D ∧ a ≠ 0 ∧ ∀ t : T, a ∉ S t) ∧
  (∀ (K : Type u) [Field K] (A : Type v) [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    (T : Type i) [Fintype T] (C : T → Type w) [∀ t, AddCommGroup (C t)]
    [∀ t, Module K (C t)] [∀ t, FiniteDimensional K (C t)] (l : (t : T) → A →ₗ[K] C t),
    Module.finrank K A - (∑ t : T, Module.finrank K (C t)) ≤
      Module.finrank K ↥(⨅ t : T, LinearMap.ker (l t)) ∧
    ((∑ t : T, Module.finrank K (C t)) < Module.finrank K A →
      ∃ a : A, a ≠ 0 ∧ ∀ t : T, l t a = 0) ∧
    (∀ [Infinite K] (J : Type j) [Finite J] (S : J → Submodule K A),
      (∑ t : T, Module.finrank K (C t)) < Module.finrank K A →
      (∀ b : J, ¬ (⨅ t : T, LinearMap.ker (l t)) ≤ S b) →
      ∃ a : A, a ≠ 0 ∧ (∀ t : T, l t a = 0) ∧ ∀ b : J, a ∉ S b))) ∧
  (∀ {K : Type u} [Field K] [IsAlgClosed K] {V Y : Scheme.{u}}
    (f : V ⟶ Spec (.of K)) [IsProper f] (p : Y ⟶ Spec (.of K)) [IsSeparated p]
    (a : V ⟶ Y), a ≫ p = f → ∀ (N : Y.Modules) (B : V.Modules)
    [Stacks.Ample.IsInvertibleModule V B], ((Scheme.Modules.pullback a).obj N ≅ B) →
    Function.Surjective (pullbackSectionTop a N) →
    (∀ (Z : Scheme.{u}) (r : Z ⟶ V), IsClosedImmersion r →
      IsZeroDimensionalOfDegree (r ≫ f) 2 → Function.Surjective (pullbackSectionTop r B)) →
    IsClosedImmersion a) ∧
  ((∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (Y : Scheme.{u})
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
        v = ∑ t ∈ T, c t • (L.presheaf.Γgerm x).hom t) ∧
   (∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (Y : Scheme.{u})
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
             Module.finrank φ.ker.subscheme.functionField Y.functionField) = 2)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2400000 in
theorem sharedGeometry_contract_eq :
    SharedGeometryStatement.{u,v,w,i,j} = ExpandedSharedGeometryStatement.{u,v,w,i,j} := rfl

#check SharedGeometryStatement.{u,v,w,i,j}
#check ExpandedSharedGeometryStatement.{u,v,w,i,j}
#print axioms sharedGeometry_contract_eq

end FanoThreefolds.PanelG.SharedGeometry
