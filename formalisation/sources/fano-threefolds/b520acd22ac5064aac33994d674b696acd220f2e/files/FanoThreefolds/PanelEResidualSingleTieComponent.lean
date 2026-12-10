module

public import FanoThreefolds.PanelEResidualSingleTieWeights
public import MMP.AlgebraicGeometry.MMP.BasepointFree.TieBreakerNonvanishing
public import MMP.AlgebraicGeometry.Vanishing.KawamataViehwegRoundUp
import all MMP.AlgebraicGeometry.MMP.BasepointFree.TieBreakerNonvanishing

open AlgebraicGeometry CategoryTheory MMP.Mori
open scoped Stacks.SmallDerivedModel
open MMP.FourfoldProofs.Km3aBpfNonvanishingOnDivisorProof

public noncomputable section
namespace FanoThreefolds.PanelE

/-- Vanishing on the distinguished smooth component after replacing the
restricted Cartier divisor by another whose difference is nef. The round-up
in the conclusion is the restriction of the actual upstairs round-up. -/
theorem singleTie_component_vanishing
    {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{0}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] {sX : X ⟶ Spec (.of k)}
    [QuasiCompact sX] {Y : Scheme.{0}} [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    {f : Y ⟶ X} {K D : Divisor X} {n l : ℕ} {F : Fin l → MMP.Mori.PrimeDivisor Y}
    {aj pj : Fin l → ℚ} {rj : Fin l → ℕ} {j : Fin l} {c : ℚ}
    (h : IsBasepointFreeTieBreaker sX (n + 1) K 0 D 1 1 f F aj pj rj j c)
    {KY : Divisor Y} (canY : KY.IsCanonicalDivisor (f ≫ sX) (n + 1)) {P : Divisor Y}
    (one : (Divisor.toQDivisor (P - KY - Finsupp.single (F j) 1) +
      tieBreakerBoundary F (fun i => (rj i : ℚ)) aj pj j c).IsAmple)
    [IsLocallyNoetherian (F j).idealSheaf.subscheme] [IsNormal (F j).idealSheaf.subscheme]
    [CompactSpace (F j).idealSheaf.subscheme]
    [AlgebraicGeometry.IsProjectiveVariety k ((F j).idealSheaf.subschemeι ≫ f ≫ sX)]
    (smS : IsSmoothScheme ((F j).idealSheaf.subschemeι ≫ f ≫ sX))
    {KS U N : Divisor (F j).idealSheaf.subscheme}
    (canS : KS.IsCanonicalDivisor ((F j).idealSheaf.subschemeι ≫ f ≫ sX) n)
    (restricted : Nonempty (U.divisorialSheaf ≅
      (Scheme.Modules.pullback (F j).idealSheaf.subschemeι).obj P.divisorialSheaf))
    (nef : (Divisor.toQDivisor N - Divisor.toQDivisor U).IsNef k
      ((F j).idealSheaf.subschemeι ≫ f ≫ sX)) (i : ℤ) (positive : 0 < i) :
    Subsingleton (Stacks.Duality.derivedCohomologyOverField ((F j).idealSheaf.subschemeι ≫ f ≫ sX)
      ((DerivedCategory.singleFunctor (F j).idealSheaf.subscheme.Modules 0).obj
        (N + (tieBreakerBoundary F (fun z => (rj z : ℚ)) aj pj j c).roundUp.restrictPrimeDivisor
          (F j)).divisorialSheaf) i) := by
  classical
  letI : AlgebraicGeometry.IsProjectiveVariety k (f ≫ sX) := h.isProjectiveVariety
  let g := (F j).idealSheaf.subschemeι ≫ f ≫ sX
  let A := tieBreakerBoundary F (fun z => (rj z : ℚ)) aj pj j c
  let AS := A.restrictPrimeDivisor (F j)
  have smY := h.isLogResolution.isSmoothScheme
  letI : Smooth (f ≫ sX) := (isSmoothScheme_iff _).mp smY
  have noS : A.coeff (F j) = 0 := coeff_tieBreakerBoundary_self h.injective _ _ _ _ _
  have ampleU : (Divisor.toQDivisor U + AS - Divisor.toQDivisor KS).IsAmple := by
    refine QDivisor.isAmple_add_restrictPrimeDivisor_sub_of_isAmple (f ≫ sX) smY (F j) smS
      canY canS (MMP.Fourfold.isCartier_of_isSmoothScheme smY P) noS ?_
      (MMP.Fourfold.isCartier_of_isSmoothScheme smS U) restricted
    convert one using 1 <;> simp only [map_sub] <;> abel
  have ampleN : (Divisor.toQDivisor (N - KS) + AS).IsAmple := by
    have eqn : Divisor.toQDivisor (N - KS) + AS =
        (Divisor.toQDivisor U + AS - Divisor.toQDivisor KS) +
          (Divisor.toQDivisor N - Divisor.toQDivisor U) := by rw [map_sub]; abel
    rw [eqn]
    exact singleTie_ample_add_nef g ampleU nef
  have unionSNC : DivisorWithCoeffs.IsSNC (f ≫ sX)
      (Finsupp.single (F j) (1 : ℤ) + ∑ z ∈ Finset.univ.erase j, Finsupp.single (F z) (1 : ℤ)) := by
    rw [Finset.add_sum_erase _ (fun z => Finsupp.single (F z) (1 : ℤ)) (Finset.mem_univ j)]
    exact h.isSNC
  have sncS : AS.IsSNC g := (isSNC_and_coeff_restrictPrimeDivisor (f ≫ sX) F h.injective
    _ (Finset.notMem_erase j _) unionSNC (fun z => -c * (rj z : ℚ) + aj z - pj z)).1
  have commutes := DivisorWithCoeffs.restrictPrimeDivisor_roundUp (f ≫ sX) (R := ℚ) inferInstance
    smY (F j) smS 0 Divisor.isCartier_zero
    (by simpa using (show ¬ ((F j).support : Set Y) ⊆ ∅ from
      fun hp => hp (MMP.Flips.primeDivisor_genericPoint_mem_support _))) A noS
    (h.isSNC.of_support_subset (support_single_add_tieBreakerBoundary_subset h.injective _ _ _ _ _))
  simp only [map_zero, zero_add] at commutes
  obtain ⟨ne, bi⟩ := QDivisor.isNef_and_isBig_of_isAmple g ampleN
  have vanish := subsingleton_derivedCohomologyOverField_divisorialSheaf_canonical_add_roundUp g
    smS canS (N - KS) AS sncS ne bi i positive
  have eqn : KS + (Divisor.toQDivisor (N - KS) + AS).roundUp = N + A.roundUp.restrictPrimeDivisor (F j) := by
    rw [commutes]
    ext V
    simp only [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_roundUp,
      Divisor.coeff_toQDivisor, DivisorWithCoeffs.coeff_sub, Int.ceil_intCast_add]
    ring
  rw [eqn] at vanish
  exact vanish

end FanoThreefolds.PanelE
