import FanoThreefolds

universe u v w i j

example : FanoThreefolds.PanelE.GeneralAnticanonicalStatement.{u} =
    FanoThreefolds.PanelE.Audit.ExpandedGeneralAnticanonical.{u} := rfl

section
open AlgebraicGeometry CategoryTheory Opposite
open Stacks.Divisors (IsEffectiveCartierDivisor divisorSheaf)

example (V : CohenMacaulayCurveSituation.{u}) [IsIntegral V.X]
    (T : V.X.IdealSheafData) (z : topologicalKrullDim T.subscheme ≤ 0) (l : V.subschemeDegree T = 2)
    (A : V.X.Modules) [Stacks.Ample.IsInvertibleModule V.X A]
    (w : A ≅ Stacks.Duality.dualizingSheafOverField V.f)
    (bad : ¬ Function.Surjective ((V.subschemeRestrictionπ T A).val.app (op ⊤)))
    (D : V.X.IdealSheafData) [IsEffectiveCartierDivisor D]
    (one : invertibleCurveDegree V.k V.f V.dimension_one.le (divisorSheaf D) = 1) :
    ∃ T' : V.X.IdealSheafData, T' ≤ D ∧ topologicalKrullDim T'.subscheme ≤ 0 ∧
      V.subschemeDegree T' = 2 ∧
      Nonempty (Stacks.ClosedImmersion.idealSheaf T.subschemeι.toLRSHom.toShHom ≅
        Stacks.ClosedImmersion.idealSheaf T'.subschemeι.toLRSHom.toShHom) ∧
      ¬ Function.Surjective ((V.subschemeRestrictionπ T' A).val.app (op ⊤)) :=
  FanoThreefolds.PanelE.canonicalLengthTwo_moves_through_point V T z l A w bad D one

end

section

open AlgebraicGeometry CategoryTheory Opposite

namespace FanoThreefolds.PanelE.Audit
attribute [local instance] recognitionDivisorInvertible
set_option maxRecDepth 8000


example {K : Type u} [Field K] {Y : Scheme.{u}} (p : Y ⟶ Spec (.of K))
    [IsProjectiveVariety K p] [Smooth p] (hY : topologicalKrullDim Y = 3)
    (A : Y.Modules) [Stacks.Ample.IsInvertibleModule Y A]
    (topForms : A ≅ Stacks.SheafOfModules.dualSheaf Y.presheaf Y.ringCatSheaf.2
      (Scheme.Hom.relativeDifferentialForms p 3)) (f : A.sections) (hf : IsRegularSection _ _ f) :
    let B := zeroScheme Y A (f.eval (op ⊤))
    let A₁ := (Scheme.Modules.pullback B.subschemeι).obj A
    letI := isInvertible_pullbackObj B.subschemeι A
    ∀ (h : A₁.sections), IsRegularSection _ _ h →
      let T := zeroScheme B.subscheme A₁ (h.eval (op ⊤))
      Nonempty (Stacks.Duality.dualizingSheafOverField (T.subschemeι ≫ (B.subschemeι ≫ p)) ≅
        (Scheme.Modules.pullback T.subschemeι).obj ((Scheme.Modules.pullback B.subschemeι).obj A)) :=
  anticanonicalPairDualizing p hY A topForms f hf

example {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] {Y : Scheme.{u}}
    (p : Y ⟶ Spec (.of K)) [IsProjectiveVariety K p] [Smooth p] (d : topologicalKrullDim Y = 3)
    (A : Y.Modules) [Stacks.Ample.IsInvertibleModule Y A]
    (w : A ≅ Stacks.SheafOfModules.dualSheaf Y.presheaf Y.ringCatSheaf.2
      (Scheme.Hom.relativeDifferentialForms p 3)) (ample : Scheme.Modules.IsAmple Y A)
    (base : ¬ ∀ (y : Y) (v : TopCat.Presheaf.stalk (C := Ab.{u}) A.presheaf y),
      ∃ (T : Finset (Γ(A,⊤))) (c : Γ(A,⊤) → Y.presheaf.stalk y),
        v = ∑ i ∈ T, c i • (A.presheaf.Γgerm y).hom i)
    (s₁ : A.sections) (reg₁ : IsRegularSection _ _ s₁) :
    let B := zeroScheme Y A (s₁.eval (op ⊤))
    let M := (Scheme.Modules.pullback B.subschemeι).obj A
    letI := isInvertible_pullbackObj B.subschemeι A
    ∀ (s₂ : M.sections), IsRegularSection _ _ s₂ →
      let T := zeroScheme B.subscheme M (s₂.eval (op ⊤))
      letI : LocallyOfFiniteType (T.subschemeι ≫ B.subschemeι ≫ p) :=
        @IsProper.toLocallyOfFiniteType _ _ _ (properPairCutProjection p B T)
      topologicalKrullDim T.subscheme = 1 →
      ∃ (z : T.subscheme) (hz : IsClosed ({z} : Set T.subscheme)),
        let P := (pointOfClosedPoint (T.subschemeι ≫ B.subschemeι ≫ p) z hz).ker
        let I : T.subscheme.Modules := Stacks.ClosedImmersion.idealSheaf P.subschemeι.toLRSHom.toShHom
        let O : T.subscheme.Modules := SheafOfModules.unit T.subscheme.ringCatSheaf
        ¬ ∀ φ : I ⟶ O, ∃ b : O ⟶ O, Stacks.IdealSheafSequence.divisorIdealMap P ≫ b = φ :=
  anticanonicalPair_has_nonextendingPointIdeal p d A w ample base s₁ reg₁

example (B : CohenMacaulayCurveSituation.{u}) (J : B.X.IdealSheafData) (W : B.X.Modules)
    [Stacks.Ample.IsInvertibleModule B.X W] (w : W ≅ Stacks.Duality.dualizingSheafOverField B.f) :
    Function.Surjective ((B.subschemeRestrictionπ J W).val.app (op ⊤)) ↔
      ∀ φ : Stacks.ClosedImmersion.idealSheaf J.subschemeι.toLRSHom.toShHom ⟶
          SheafOfModules.unit B.X.ringCatSheaf,
        ∃ f : SheafOfModules.unit B.X.ringCatSheaf ⟶ SheafOfModules.unit B.X.ringCatSheaf,
          Stacks.IdealSheafSequence.divisorIdealMap J ≫ f = φ :=
  canonicalRestriction_iff_idealMapsExtend B W w J

/-- The same test on the actual pullback sections on the closed test scheme. -/
example (B : CohenMacaulayCurveSituation.{u}) (J : B.X.IdealSheafData) (W : B.X.Modules)
    [Stacks.Ample.IsInvertibleModule B.X W] (w : W ≅ Stacks.Duality.dualizingSheafOverField B.f) :
    Function.Surjective (pullbackSectionTop J.subschemeι W) ↔
      ∀ φ : Stacks.ClosedImmersion.idealSheaf J.subschemeι.toLRSHom.toShHom ⟶
          SheafOfModules.unit B.X.ringCatSheaf,
        ∃ f : SheafOfModules.unit B.X.ringCatSheaf ⟶ SheafOfModules.unit B.X.ringCatSheaf,
          Stacks.IdealSheafSequence.divisorIdealMap J ≫ f = φ :=
  (canonicalTest_restriction_iff B J W).symm.trans (canonicalRestriction_iff_idealMapsExtend B W w J)


end FanoThreefolds.PanelE.Audit
end

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite


example (S : CohenMacaulayCurveSituation.{u}) [IsIntegral S.X] {m : ℕ}
    (f : S.X ⟶ AlgebraicGeometry.Proj (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading S.k m))
    (hf : f ≫ Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff S.k m = S.f)
    (pol : (Scheme.Modules.pullback f).obj (ProjectiveSpectrum.Proj.twistingSheaf
      (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading S.k m) 1) ≅ Stacks.Duality.dualizingSheafOverField S.f)
    (P : S.X.IdealSheafData) [Stacks.Divisors.IsEffectiveCartierDivisor P]
    [IsIso (P.subschemeι ≫ S.f)]
    (y : Spec (.of S.k) ⟶ AlgebraicGeometry.Proj (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading S.k m))
    (hc : IsPullback P.subschemeι (P.subschemeι ≫ S.f) f y) :
    ∀ (T : Scheme.{u}) (t : T ⟶ S.X), IsClosedImmersion t →
      IsZeroDimensionalOfDegree (t ≫ S.f) 2 →
      Function.Surjective (pullbackSectionTop t ((Scheme.Modules.pullback f).obj
        (ProjectiveSpectrum.Proj.twistingSheaf (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading S.k m) 1))) :=
  FanoThreefolds.PanelE.canonicalCurve_separates_of_singlePointFibre S f hf pol P y hc
end

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite


attribute [local instance] MvPolynomial.gradedAlgebra

example (S : CohenMacaulayCurveSituation.{u}) [IsAlgClosed S.k] [IsIntegral S.X]
    {Y : Scheme.{u}} [IsIntegral Y] (f : S.X ⟶ Y) [IsFinite f] [IsDominant f]
    (deg : degreeOver f = 1) {m : ℕ}
    (j : Y ⟶ AlgebraicGeometry.Proj (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading S.k m))
    [IsClosedImmersion j]
    (h : (f ≫ j) ≫ Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff S.k m = S.f)
    (polarization : (Scheme.Modules.pullback (f ≫ j)).obj
        (ProjectiveSpectrum.Proj.twistingSheaf (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading S.k m) 1)
        ≅ Stacks.Duality.dualizingSheafOverField S.f) :
    ∀ (T : Scheme.{u}) (r : T ⟶ S.X), IsClosedImmersion r →
      (letI := ((Scheme.ΓSpecIso (.of S.k)).inv ≫ (r ≫ S.f).appTop).hom.toAlgebra
       topologicalKrullDim T ≤ 0 ∧ Module.finrank S.k Γ(T, ⊤) = 2) →
      Function.Surjective (pullbackSectionTop r ((Scheme.Modules.pullback (f ≫ j)).obj
        (ProjectiveSpectrum.Proj.twistingSheaf (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading S.k m) 1))) :=
  FanoThreefolds.PanelE.birationalCanonicalCurve_separates S f deg j h polarization
end

section
open AlgebraicGeometry CategoryTheory Opposite FanoThreefolds
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

attribute [local instance] MvPolynomial.gradedAlgebra

example {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] {T V : Scheme.{u}}
    (q : T ⟶ Spec (.of K)) [IsProjectiveVariety K q] [Smooth q] (dt : topologicalKrullDim T = 3)
    (A : T.Modules) [Stacks.Ample.IsInvertibleModule T A]
    (can : A ≅ Stacks.SheafOfModules.dualSheaf T.presheaf T.ringCatSheaf.2
      (Scheme.Hom.relativeDifferentialForms q 3)) (ample : Scheme.Modules.IsAmple T A)
    (g : T ⟶ V) [IsFinite g] (W : V.Opens) (hg : IsIso (g ∣_ W))
    {m : ℕ} (ι : V ⟶ AlgebraicGeometry.Proj (polyGrading K m)) [IsClosedImmersion ι]
    (tri : (g ≫ ι) ≫ projToSpecCoeff K m = q)
    (pol : (Scheme.Modules.pullback (g ≫ ι)).obj
      (ProjectiveSpectrum.Proj.twistingSheaf (polyGrading K m) 1) ≅ A)
    (a : A.sections) (ar : IsRegularSection T.sheaf.obj T.ringCatSheaf.property a) :
    let S := zeroScheme T A (a.eval (op ⊤))
    let L := (Scheme.Modules.pullback S.subschemeι).obj A
    letI := isInvertible_pullbackObj S.subschemeι A
    ∀ b : L.sections, IsRegularSection S.subscheme.sheaf.obj S.subscheme.ringCatSheaf.property b →
      let C := zeroScheme S.subscheme L (b.eval (op ⊤))
      topologicalKrullDim C.subscheme = 1 → IsIntegral C.subscheme →
      (∃ x : C.subscheme, g (S.subschemeι (C.subschemeι x)) ∈ W) →
      ∀ {Z : Scheme.{u}} (z : Z ⟶ T), IsClosedImmersion z →
        (letI := ((Scheme.ΓSpecIso (.of K)).inv ≫ (z ≫ q).appTop).hom.toAlgebra
         topologicalKrullDim Z ≤ 0 ∧ Module.finrank K Γ(Z,⊤) = 2) →
        (∃ h : Z ⟶ C.subscheme, h ≫ C.subschemeι ≫ S.subschemeι = z) →
        Function.Surjective (pullbackSectionTop z A) :=
  FanoThreefolds.PanelE.anticanonicalRegularPair_separates_test q dt A can ample g W hg ι tri pol a ar

end



section
open AlgebraicGeometry CategoryTheory FanoThreefolds.PanelE
example {K : Type u} [Field K] {T : Scheme.{u}} [IsLocallyNoetherian T]
    (q : T ⟶ Spec (.of K)) [LocallyOfFiniteType q] (n : ℕ)
    (pure : RelativeDimension q (n + 2)) (cm : IsCohenMacaulay T)
    (J : T.IdealSheafData) (cart : Stacks.Divisors.IsEffectiveCartierDivisor J)
    (W : J.subscheme.Opens) (h : ∀ p : J.subscheme, p ∉ W → IsClosed ({p} : Set J.subscheme))
    [IsIntegral W.toScheme] : IsIntegral J.subscheme :=
  cartier_integral_of_integral_open q n pure cm J cart W h

end

section
open FanoThreefolds.PanelE

example (K : Type u) [Field K] {L : Type u} [Field L] [Algebra K L] {I : Type v}
    (v : I → L) (o : I) (nz : v o ≠ 0)
    (gen : IntermediateField.adjoin K (Set.range v) = ⊤)
    (drop : Algebra.trdeg K (IntermediateField.adjoin K (Set.range fun i => v i / v o)) <
       Algebra.trdeg K L) :
    Transcendental (IntermediateField.adjoin K (Set.range fun i => v i / v o)) (v o) :=
  projectionCoordinate_transcendental K v o nz gen drop

example (K : Type u) [Field K] {L : Type u} [Field L] [Algebra K L] {I : Type v}
    (v : I → L) (o : I) (nz : v o ≠ 0)
    (gen : IntermediateField.adjoin K (Set.range v) = ⊤)
    (drop : Algebra.trdeg K (IntermediateField.adjoin K (Set.range fun i => v i / v o)) <
       Algebra.trdeg K L) :
    let M := IntermediateField.adjoin K (Set.range fun i => v i / v o)
    let b : I → M := fun i => ⟨v i / v o, IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩⟩
    let a : I → Polynomial M := fun i => Polynomial.C (b i) * Polynomial.X
    ∃ h : Algebra.adjoin K (Set.range a) ≃ₐ[K] Algebra.adjoin K (Set.range v),
      ∀ i, (h ⟨a i,Algebra.subset_adjoin ⟨i,rfl⟩⟩ : L) = v i :=
  projectionChart_coneEquiv K v o nz gen drop

end

section
open AlgebraicGeometry CategoryTheory FanoThreefolds.PanelE

example {T S : Scheme.{u}} [IsIntegral T] [IsIntegral S] [IsNormal T]
    (f : T ⟶ S) [IsDominant f] [IsFinite f] (W : S.Opens) (aff : IsAffineOpen W)
    [Nonempty W] [Nonempty (f ⁻¹ᵁ W)] :
    letI := ((dominantFunctionFieldMap f).comp (S.germToFunctionField W).hom).toAlgebra
    Set.range (T.germToFunctionField (f ⁻¹ᵁ W)).hom =
      {z : T.functionField | _root_.IsIntegral Γ(S,W) z} :=
  finiteNormalChart_germs f W aff

example {T S : Scheme.{u}} [IsIntegral T] [IsIntegral S] (f : T ⟶ S)
    [IsFinite f] [IsDominant f]
    (h : letI := (dominantFunctionFieldMap f).toAlgebra
         Module.finrank S.functionField T.functionField = 1)
    (W : S.Opens) (aff : IsAffineOpen W) [Nonempty W] :
    letI := ((dominantFunctionFieldMap f).comp (S.germToFunctionField W).hom).toAlgebra
    IsFractionRing Γ(S,W) T.functionField :=
  degreeOneChart_fractionField f h W aff

end

section
open AlgebraicGeometry FanoThreefolds.PanelE.ConeVertex

example {K L : Type u} [Field K] [IsAlgClosed K] [Field L] [Algebra K L]
    {r d : ℕ} (b : Fin r → L) (h : LinearIndependent K b)
    [Smooth (Spec.map (CommRingCat.ofHom (algebraMap K (normalConeRing K b))))]
    (dimension : topologicalKrullDim (Spec (.of (normalConeRing K b))) = (d : WithBot ℕ∞)) : r ≤ d :=
  slopeCount_le_of_smooth K b h dimension

end

section
open AlgebraicGeometry CategoryTheory FanoThreefolds.PanelE
example {K : Type u} [Field K] {S T : Scheme.{u}} [IsIntegral S]
    (p : S ⟶ Spec (.of K)) (q : T ⟶ Spec (.of K)) [LocallyOfFiniteType q]
    (φ : S ⟶ T) (w : φ ≫ q = p) (U : T.Opens) (V : S.Opens) [Nonempty V]
    (vU : V ≤ φ ⁻¹ᵁ U) {I : Type v} (b : I → Γ(T,U)) :
    letI := ((Scheme.ΓSpecIso (.of K)).inv ≫ p.appTop ≫ S.germToFunctionField ⊤).hom.toAlgebra
    (Cardinal.toENat (Algebra.trdeg K (IntermediateField.adjoin K
      (Set.range fun i : I => S.germToFunctionField V (φ.appLE U V vU (b i))))) : WithBot ℕ∞) ≤
      topologicalKrullDim (closure (Set.range φ)) :=
  projected_chart_functions_trdeg_le_image p q φ w U V vU b

end

section
open AlgebraicGeometry FanoThreefolds.PanelE

example {K R S L : Type u} [Field K] [IsAlgClosed K] [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] [Field L] [Algebra K R] [Algebra K S] [Algebra K L]
    [Algebra R S] [Algebra R L] [Algebra S L] [IsScalarTower K R S] [IsScalarTower K R L]
    [IsScalarTower R S L] [IsFractionRing R L] [IsFractionRing S L] [IsIntegrallyClosed S]
    [Algebra.IsIntegral R S] [Smooth (Spec.map (CommRingCat.ofHom (algebraMap K S)))]
    {d h : ℕ} (dimension : topologicalKrullDim (Spec (.of S)) = (d : WithBot ℕ∞))
    (b : Fin h → R) (spans : Algebra.adjoin K (Set.range b) = ⊤)
    (independent : LinearIndependent K b) (j : Fin h) (more : d < h) :
    ¬ Algebra.trdeg K (IntermediateField.adjoin K (Set.range fun l =>
      algebraMap R L (b l) / algebraMap R L (b j))) < Algebra.trdeg K L :=
  smoothBirationalChart_no_directionDrop (B := S) (L := L) dimension b spans independent j more

end

section
open AlgebraicGeometry CategoryTheory FanoThreefolds.PanelE

example {K : Type u} [Field K] [IsAlgClosed K] {S Y V : Scheme.{u}}
    [IsIntegral S] [IsIntegral Y] [IsIntegral V]
    (q : Y ⟶ Spec (.of K)) (π : S ⟶ Y) [IsDominant π] [IsFinite π] [Smooth (π ≫ q)]
    (bira : letI := (dominantFunctionFieldMap π).toAlgebra
            Module.finrank Y.functionField S.functionField = 1)
    (g : V ⟶ Y) [IsDominant g] (p : V ⟶ Spec (.of K)) (overK : g ≫ q = p)
    (U : Y.Opens) (affine : IsAffineOpen U) [Nonempty U] (T : V.Opens) [Nonempty T]
    (maps : T ≤ g ⁻¹ᵁ U) {d h : ℕ} (dimS : topologicalKrullDim S = (d : WithBot ℕ∞))
    (coords : Fin h → Γ(Y,U)) (pivot : Fin h) (more : d < h) :
    letI := (projectionChartCoefficients q U).hom.toAlgebra
    letI := (projectedGenericCoefficients p).toAlgebra
    Algebra.adjoin K (Set.range coords) = ⊤ → LinearIndependent K coords →
      (Cardinal.toENat (Algebra.trdeg K (IntermediateField.adjoin K (Set.range fun j =>
        V.germToFunctionField T (g.appLE U T maps (coords j)) /
          V.germToFunctionField T (g.appLE U T maps (coords pivot))))) : WithBot ℕ∞) =
        topologicalKrullDim S :=
  degreeOneChart_directionDimension_onDominant q π bira g p overK U affine T maps dimS coords pivot more

end

section
open AlgebraicGeometry CategoryTheory FanoThreefolds.PanelE

example {T X Y P : Scheme.{u}} (u₁ : T ⟶ X) (u₂ : X ⟶ Y) (u₃ : Y ⟶ P)
    (A : P.Modules) (H : X.Modules) (e : (Scheme.Modules.pullback (u₂ ≫ u₃)).obj A ≅ H) :
    ∃ d : (Scheme.Modules.pullback ((u₁ ≫ u₂) ≫ u₃)).obj A ≅ (Scheme.Modules.pullback u₁).obj H,
      ∀ s : Γ(A,⊤), d.hom.app ⊤ (pullbackGlobalSections ((u₁ ≫ u₂) ≫ u₃) A s) =
        pullbackGlobalSections u₁ H (e.hom.app ⊤ (pullbackGlobalSections (u₂ ≫ u₃) A s)) :=
  projected_restricted_polarization_sections u₁ u₂ u₃ A H e

end

#check FanoThreefolds.PanelE.idealTwist_firstCohomology_difference_le
#check FanoThreefolds.PanelE.canonicalLengthTwo_mono_afterPoint
#check FanoThreefolds.PanelE.canonicalLengthTwo_moves_through_point
#check FanoThreefolds.PanelE.properCutProjection
#check FanoThreefolds.PanelE.properPairCutProjection
#check FanoThreefolds.PanelE.anticanonicalPairDualizing
#check FanoThreefolds.PanelE.dualizingIdeal_h1_le_one_of_mapsExtend
#check FanoThreefolds.PanelE.dualizingCurve_generates_of_pointIdealMapsExtend
#check FanoThreefolds.PanelE.anticanonicalPair_has_nonextendingPointIdeal
#check FanoThreefolds.PanelE.canonicalRestriction_iff_idealMapsExtend
#check FanoThreefolds.PanelE.anticanonicalPair_restriction_iff_idealMapsExtend
#check FanoThreefolds.PanelE.projectiveTest_constant_of_nonseparation
#check FanoThreefolds.PanelE.canonicalTest_restriction_iff
#check FanoThreefolds.PanelE.canonicalCurve_separates_of_singlePointFibre
#check FanoThreefolds.PanelE.birationalCanonicalCurve_separates
#check FanoThreefolds.PanelE.degreeOne_toImage_of_closed_on_open
#check FanoThreefolds.PanelE.degreeOne_closedCut_on_iso_open
#check FanoThreefolds.PanelE.anticanonicalRegularPair_separates_test
#check FanoThreefolds.PanelE.failedPolarizedTest_overClosedPoint
#check FanoThreefolds.PanelE.integral_of_integral_open_of_closed_complement
#check FanoThreefolds.PanelE.cartier_integral_of_integral_open
#check FanoThreefolds.PanelE.projected_regularPair_integral_of_integral_open
#check FanoThreefolds.PanelE.projected_point_closed_in_finite_fiber
#check FanoThreefolds.PanelE.projected_regularPair_integral_away_fiber
#check FanoThreefolds.PanelE.projectionCoordinate_transcendental
#check FanoThreefolds.PanelE.projectionChart_coneEquiv
#check FanoThreefolds.PanelE.projectionChartCoefficients_over
#check FanoThreefolds.PanelE.finiteNormalChart_germs
#check FanoThreefolds.PanelE.degreeOneChart_fractionField
#check FanoThreefolds.PanelE.ConeVertex.normalCone_constant_mem
#check FanoThreefolds.PanelE.ConeVertex.vertexValue_spec
#check FanoThreefolds.PanelE.ConeVertex.vertexValue_surjective
#check FanoThreefolds.PanelE.ConeVertex.generator_val
#check FanoThreefolds.PanelE.ConeVertex.generator_mem
#check FanoThreefolds.PanelE.ConeVertex.firstCoefficient_zero_of_mem_square
#check FanoThreefolds.PanelE.ConeVertex.independent_tangentClass
#check FanoThreefolds.PanelE.ConeVertex.independent_succ_le_jetRank
#check FanoThreefolds.PanelE.ConeVertex.rationalVertex_over
#check FanoThreefolds.PanelE.ConeVertex.rationalVertex_point
#check FanoThreefolds.PanelE.ConeVertex.slopeCount_le_of_smooth
#check FanoThreefolds.PanelE.ConeVertex.subtypeSlopes_generate
#check FanoThreefolds.PanelE.ConeVertex.coneRatFunc_isFractionRing
#check FanoThreefolds.PanelE.ConeVertex.polynomialClosure_in_ratFunc
#check FanoThreefolds.PanelE.projected_nonempty_top
#check FanoThreefolds.PanelE.projected_chart_functions_trdeg_le_image
#check FanoThreefolds.PanelE.projected_direction_trdeg_pullback
#check FanoThreefolds.PanelE.projected_chart_coefficients_eq
#check FanoThreefolds.PanelE.normalizedChart_coneIso
#check FanoThreefolds.PanelE.smoothBirationalChart_no_directionDrop
#check FanoThreefolds.PanelE.degreeOneFiniteImage_directionDimension
#check FanoThreefolds.PanelE.dimension_eq_functionField_trdeg
#check FanoThreefolds.PanelE.degreeOneChart_directionDimension_eq
#check FanoThreefolds.PanelE.degreeOneChart_directionDimension_onDominant
#check FanoThreefolds.PanelE.projected_pullback_polarization_sections
#check FanoThreefolds.PanelE.projected_restricted_polarization_sections

#print axioms FanoThreefolds.PanelE.GeneralAnticanonicalStatement
#print axioms FanoThreefolds.PanelE.Audit.ExpandedGeneralAnticanonical
#print axioms FanoThreefolds.PanelE.idealTwist_firstCohomology_difference_le
#print axioms FanoThreefolds.PanelE.canonicalLengthTwo_mono_afterPoint
#print axioms FanoThreefolds.PanelE.canonicalLengthTwo_moves_through_point
#print axioms FanoThreefolds.PanelE.properCutProjection
#print axioms FanoThreefolds.PanelE.properPairCutProjection
#print axioms FanoThreefolds.PanelE.anticanonicalPairDualizing
#print axioms FanoThreefolds.PanelE.IdealMapsExtend
#print axioms FanoThreefolds.PanelE.dualizingIdeal_h1_le_one_of_mapsExtend
#print axioms FanoThreefolds.PanelE.dualizingCurve_generates_of_pointIdealMapsExtend
#print axioms FanoThreefolds.PanelE.anticanonicalPair_has_nonextendingPointIdeal
#print axioms FanoThreefolds.PanelE.canonicalRestriction_iff_idealMapsExtend
#print axioms FanoThreefolds.PanelE.anticanonicalPair_restriction_iff_idealMapsExtend
#print axioms FanoThreefolds.PanelE.projectiveTest_constant_of_nonseparation
#print axioms FanoThreefolds.PanelE.canonicalTest_restriction_iff
#print axioms FanoThreefolds.PanelE.canonicalCurve_separates_of_singlePointFibre
#print axioms FanoThreefolds.PanelE.birationalCanonicalCurve_separates
#print axioms FanoThreefolds.PanelE.degreeOne_toImage_of_closed_on_open
#print axioms FanoThreefolds.PanelE.degreeOne_closedCut_on_iso_open
#print axioms FanoThreefolds.PanelE.anticanonicalRegularPair_separates_test
#print axioms FanoThreefolds.PanelE.failedPolarizedTest_overClosedPoint
#print axioms FanoThreefolds.PanelE.integral_of_integral_open_of_closed_complement
#print axioms FanoThreefolds.PanelE.cartier_integral_of_integral_open
#print axioms FanoThreefolds.PanelE.projected_regularPair_integral_of_integral_open
#print axioms FanoThreefolds.PanelE.projected_point_closed_in_finite_fiber
#print axioms FanoThreefolds.PanelE.projected_regularPair_integral_away_fiber
#print axioms FanoThreefolds.PanelE.directionField
#print axioms FanoThreefolds.PanelE.directionCoordinate
#print axioms FanoThreefolds.PanelE.projectionCoordinate_transcendental
#print axioms FanoThreefolds.PanelE.projectionChart_coneEquiv
#print axioms FanoThreefolds.PanelE.projectionChartCoefficients
#print axioms FanoThreefolds.PanelE.projectionChartCoefficients_over
#print axioms FanoThreefolds.PanelE.finiteNormalChart_germs
#print axioms FanoThreefolds.PanelE.degreeOneChart_fractionField
#print axioms FanoThreefolds.PanelE.ConeVertex.coneRing
#print axioms FanoThreefolds.PanelE.ConeVertex.normalConeRing
#print axioms FanoThreefolds.PanelE.ConeVertex.normalCone_constant_mem
#print axioms FanoThreefolds.PanelE.ConeVertex.vertexValue
#print axioms FanoThreefolds.PanelE.ConeVertex.vertexValue_spec
#print axioms FanoThreefolds.PanelE.ConeVertex.vertexIdeal
#print axioms FanoThreefolds.PanelE.ConeVertex.vertexValue_surjective
#print axioms FanoThreefolds.PanelE.ConeVertex.generator
#print axioms FanoThreefolds.PanelE.ConeVertex.generator_val
#print axioms FanoThreefolds.PanelE.ConeVertex.generator_mem
#print axioms FanoThreefolds.PanelE.ConeVertex.firstCoefficient_zero_of_mem_square
#print axioms FanoThreefolds.PanelE.ConeVertex.firstCoefficient
#print axioms FanoThreefolds.PanelE.ConeVertex.tangentClass
#print axioms FanoThreefolds.PanelE.ConeVertex.independent_tangentClass
#print axioms FanoThreefolds.PanelE.ConeVertex.independent_succ_le_jetRank
#print axioms FanoThreefolds.PanelE.ConeVertex.coneProjection
#print axioms FanoThreefolds.PanelE.ConeVertex.rationalVertex
#print axioms FanoThreefolds.PanelE.ConeVertex.rationalVertex_over
#print axioms FanoThreefolds.PanelE.ConeVertex.rationalVertex_point
#print axioms FanoThreefolds.PanelE.ConeVertex.slopeCount_le_of_smooth
#print axioms FanoThreefolds.PanelE.ConeVertex.subtypeSlopes_generate
#print axioms FanoThreefolds.PanelE.ConeVertex.coneRatFunc_isFractionRing
#print axioms FanoThreefolds.PanelE.ConeVertex.polynomialClosure_in_ratFunc
#print axioms FanoThreefolds.PanelE.ConeVertex.coneNormalizationEquiv
#print axioms FanoThreefolds.PanelE.projected_nonempty_top
#print axioms FanoThreefolds.PanelE.projectedGenericCoefficients
#print axioms FanoThreefolds.PanelE.projected_chart_functions_trdeg_le_image
#print axioms FanoThreefolds.PanelE.projected_direction_trdeg_pullback
#print axioms FanoThreefolds.PanelE.projected_chart_coefficients_eq
#print axioms FanoThreefolds.PanelE.normalizedChart_coneIso
#print axioms FanoThreefolds.PanelE.smoothBirationalChart_no_directionDrop
#print axioms FanoThreefolds.PanelE.degreeOneFiniteImage_directionDimension
#print axioms FanoThreefolds.PanelE.dimension_eq_functionField_trdeg
#print axioms FanoThreefolds.PanelE.degreeOneChart_directionDimension_eq
#print axioms FanoThreefolds.PanelE.degreeOneChart_directionDimension_onDominant
#print axioms FanoThreefolds.PanelE.projected_pullback_polarization_sections
#print axioms FanoThreefolds.PanelE.projected_restricted_polarization_sections
