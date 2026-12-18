module

public import FanoThreefolds.PanelEResidualSingleTieComponent
public import FanoThreefolds.PanelEResidualSingleTieRestriction
public import FanoThreefolds.PanelEResidualSingleTieRestrictedEffective
import all MMP.AlgebraicGeometry.MMP.BasepointFree.TieBreakerNonvanishing

open AlgebraicGeometry CategoryTheory MMP.Mori
open scoped Stacks.SmallDerivedModel
open MMP.FourfoldProofs.Km3aBpfNonvanishingOnDivisorProof

public section
namespace FanoThreefolds.PanelE

/-- The same rounded boundary gives sectionlessness at the original representative,
an effective divisor on the distinguished component, and vanishing for every nef
replacement. All restrictions use the chosen adapted resolution. -/
theorem singleTie_rounded_component_sections
    {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{0}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] {sX : X ⟶ Spec (.of k)}
    [QuasiCompact sX] {Y : Scheme.{0}} [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    {f : Y ⟶ X} {K D : Divisor X} {l : ℕ} {F : Fin l → MMP.Mori.PrimeDivisor Y}
    {aj pj : Fin l → ℚ} {rj : Fin l → ℕ} {j : Fin l} {c : ℚ}
    (tie : IsBasepointFreeTieBreaker sX 4 K 0 D 1 1 f F aj pj rj j c)
    {KY P : Divisor Y} (can : KY.IsCanonicalDivisor (f ≫ sX) 4)
    {safe : ∀ Z : irreducibleComponents Y, f (componentGenericPoint Y Z) ∉ D.supp}
    (pull : D.IsPullback f safe P) (base : f (F j).genericPoint ∈ (D.baseLocus : Set X))
    (one : (Divisor.toQDivisor (P - KY - Finsupp.single (F j) 1) +
      tieBreakerBoundary F (fun i => (rj i : ℚ)) aj pj j c).IsAmple)
    [IsLocallyNoetherian (F j).idealSheaf.subscheme] [IsNormal (F j).idealSheaf.subscheme]
    [CompactSpace (F j).idealSheaf.subscheme]
    [AlgebraicGeometry.IsProjectiveVariety k ((F j).idealSheaf.subschemeι ≫ f ≫ sX)]
    (sm : IsSmoothScheme ((F j).idealSheaf.subschemeι ≫ f ≫ sX))
    {KS U : Divisor (F j).idealSheaf.subscheme}
    (canS : KS.IsCanonicalDivisor ((F j).idealSheaf.subschemeι ≫ f ≫ sX) 3)
    (eU : Nonempty (U.divisorialSheaf ≅
      (Scheme.Modules.pullback (F j).idealSheaf.subschemeι).obj P.divisorialSheaf)) :
    let g := (F j).idealSheaf.subschemeι ≫ f ≫ sX
    let R := (tieBreakerBoundary F (fun i => (rj i : ℚ)) aj pj j c).roundUp.restrictPrimeDivisor (F j)
    0 ≤ R ∧ Subsingleton Γ((U + R).divisorialSheaf, ⊤) ∧ Subsingleton Γ(U.divisorialSheaf, ⊤) ∧
      ∀ T : Divisor (F j).idealSheaf.subscheme, ((Divisor.toQDivisor T) - (Divisor.toQDivisor U)).IsNef k g →
        ∀ i : ℤ, 0 < i → Subsingleton (Stacks.Duality.derivedCohomologyOverField g
          ((DerivedCategory.singleFunctor (F j).idealSheaf.subscheme.Modules 0).obj
            (T + R).divisorialSheaf) i) := by
  intro g R
  letI : AlgebraicGeometry.IsProjectiveVariety k (f ≫ sX) := tie.isProjectiveVariety
  letI : Smooth (f ≫ sX) := (isSmoothScheme_iff _).mp tie.isLogResolution.isSmoothScheme
  letI : AlgebraicGeometry.IsSmoothVariety k (f ≫ sX) := ⟨⟩
  letI : Smooth g := (isSmoothScheme_iff _).mp sm
  letI : IsNoetherian Y := ⟨⟩
  let B := tieBreakerBoundary F (fun i => (rj i : ℚ)) aj pj j c
  have effective : 0 ≤ B.roundUp := tie.isEffective_roundUp_tieBreakerBoundary.1
  have noS : B.roundUp.coeff (F j) = 0 := by
    rw [DivisorWithCoeffs.coeff_roundUp]
    change ⌈(tieBreakerBoundary F (fun i => (rj i : ℚ)) aj pj j c).coeff (F j)⌉ = (0 : ℤ)
    rw [coeff_tieBreakerBoundary_self tie.injective, Int.ceil_zero]
  have z := singleTie_component_sectionless tie can pull base one
  obtain ⟨allZero, untwisted⟩ :=
    singleTie_sectionless_restriction_of_effective (f ≫ sX) (F j) P B.roundUp effective noS U eU z
  exact ⟨singleTie_restricted_effective (F j) B.roundUp effective noS, allZero, untwisted,
    fun _ nef i hi => singleTie_component_vanishing (n := 3) tie can one sm canS eU nef i hi⟩

end FanoThreefolds.PanelE
