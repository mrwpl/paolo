import FanoThreefolds.PanelEResidualMixedGapFactors
import FanoThreefolds.PanelEPointCurveProductFourfold
import MMP.AlgebraicGeometry.Divisor.SmoothWeilCartier

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MMP.Mori
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.SheafOfModules (pullbackPicardHom pullbackPicardHom_picardClass)

universe u
namespace FanoThreefolds.PanelE

attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Both ample differences for an actual pair of original members on X × P¹. On an integral
closed centre over a sectionless Stein curve the Cartier line being tested is the pullback of the
curve's dualizing sheaf. All divisors representing the rational boundary live on the product. -/
theorem residualMixed_product_gaps {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [AlgebraicGeometry.IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3) :
    let A := sheafDual (canonicalBundle s)
    letI := PanelG.threefoldAnticanonicalInvertible s dim
    let p := projToSpecCoeff k 1
    let W := pullback s p
    let f := pullback.fst s p
    letI productSmooth : AlgebraicGeometry.IsSmoothVariety k (f ≫ s) := productDatum_smoothVariety s
    letI : IsLocallyNoetherian W :=
      @LocallyOfFiniteType.isLocallyNoetherian _ _ (f ≫ s) productSmooth.toLocallyOfFiniteType
        (isLocallyNoetherian_Spec.mpr inferInstance)
    letI : CompactSpace W := @QuasiCompact.compactSpace_of_compactSpace _ _ (f ≫ s)
      productSmooth.toQuasiCompact PrimeSpectrum.compactSpace
    letI : IsNormal W := @isNormal_of_smooth_over_field k _ W (f ≫ s) productSmooth.toSmooth
    letI : IsIntegral W := productSmooth.toIsVariety.toIsIntegral
    Scheme.Modules.IsAmple X A → ∀ (K D : Divisor W), K.IsCanonicalDivisor (f ≫ s) 4 →
    (D.divisorialSheaf ≅ (Scheme.Modules.pullback f).obj A) →
    ∀ (s₁ s₂ : D.divisorialSubmodule ⊤) (h₁ : s₁ ≠ 0) (h₂ : s₂ ≠ 0) (c : ℚ),
      0 < c → c ≤ 3/2 →
      let boundary := (c/2) • Divisor.toQDivisor (D.zeroDivisor s₁ h₁ + D.zeroDivisor s₂ h₂)
      (Divisor.toQDivisor D - (Divisor.toQDivisor K + boundary)).IsAmple ∧
        ∀ (C Q : Scheme.{u}) [IsIntegral Q] (b : C ⟶ X) [AlgebraicGeometry.IsCurve k (b ≫ s)]
          [IsGorenstein C] [IsProper (b ≫ s)] (dc : topologicalKrullDim C = 1)
          (i : Q ⟶ W) [IsClosedImmersion i] (h : Q ⟶ C) [IsIso h.c],
          h ≫ b = i ≫ f → Scheme.Modules.IsAmple C ((Scheme.Modules.pullback b).obj A) →
          Subsingleton Γ((Scheme.Modules.pullback h).obj ((Scheme.Modules.pullback b).obj A), ⊤) →
          ∃ N : Q.CartierDivisor,
            Nonempty (MMP.CartierDivisor.sheaf N ≅ (Scheme.Modules.pullback h).obj
              (Stacks.Duality.dualizingSheafOverField (b ≫ s))) ∧
            ∃ m : ℕ, 0 < m ∧ ∃ E : Divisor W,
              Divisor.toQDivisor E = (m : ℚ) • (Divisor.toQDivisor K + boundary) ∧ E.IsCartier ∧
              ∃ V : Q.CartierDivisor, Stacks.Ample.IsAmple Q (MMP.CartierDivisor.sheaf V) ∧
                Nonempty (MMP.CartierDivisor.sheaf (m • N - V) ≅
                  (Scheme.Modules.pullback i).obj E.divisorialSheaf) := by
  let A := sheafDual (canonicalBundle s)
  let p := projToSpecCoeff k 1
  let W := pullback s p
  let P := AlgebraicGeometry.Proj (polyGrading k 1)
  let f := pullback.fst s p
  let g := pullback.snd s p
  let U := twistingSheaf (polyGrading k 1) 1
  letI : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
  letI : Stacks.Ample.IsInvertibleModule P U :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf _
      (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 1) 1
  letI productSmooth : AlgebraicGeometry.IsSmoothVariety k (f ≫ s) := productDatum_smoothVariety s
  letI : IsLocallyNoetherian W :=
    @LocallyOfFiniteType.isLocallyNoetherian _ _ (f ≫ s) productSmooth.toLocallyOfFiniteType
      (isLocallyNoetherian_Spec.mpr inferInstance)
  letI : CompactSpace W := @QuasiCompact.compactSpace_of_compactSpace _ _ (f ≫ s)
    productSmooth.toQuasiCompact PrimeSpectrum.compactSpace
  letI : IsNormal W := @isNormal_of_smooth_over_field k _ W (f ≫ s) productSmooth.toSmooth
  letI : IsIntegral W := productSmooth.toIsVariety.toIsIntegral
  refine fun amp K D canonical matchD s₁ s₂ h₁ h₂ c positive bound => ?_
  let cart : ∀ V : Divisor W, V.IsCartier :=
    (MMP.Mori.Divisor.cartier_weil_dictionary_of_isSmoothVariety k (f ≫ s)).1
  letI := (cart D).isInvertibleModule_divisorialSheaf
  letI := (cart K).isInvertibleModule_divisorialSheaf
  letI := isInvertible_pullbackObj f A
  have dc : residualMixedWeilPicard cart D = pullbackPicardHom f (pointLineClass A) :=
    ((W.picardClass_eq_iff D.divisorialSheaf ((Scheme.Modules.pullback f).obj A) _ _).2
      ⟨matchD⟩).trans (pullbackPicardHom_picardClass f A _).symm
  have kc : residualMixedWeilPicard cart K = -pullbackPicardHom f (pointLineClass A) -
      (2 : ℤ) • pullbackPicardHom g (pointLineClass U) := productDatum_canonicalPicardClass s dim K canonical
  have ampU : Stacks.Ample.IsAmple P U := Stacks.ProjectiveSpace.isAmple_twistingSheaf_one k 1
  refine ⟨residualMixed_ambient_ample s p A U
    ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X A).1 amp) ampU
    cart K D s₁ s₂ h₁ h₂ dc kc c positive bound, ?_⟩
  intro C Q _ b _ _ _ dimC i _ h _ factorization ampL zero
  exact residualMixed_centre_gap s p b dimC i h factorization A U ampU ampL zero
    cart K D s₁ s₂ h₁ h₂ dc kc c positive bound

end FanoThreefolds.PanelE
