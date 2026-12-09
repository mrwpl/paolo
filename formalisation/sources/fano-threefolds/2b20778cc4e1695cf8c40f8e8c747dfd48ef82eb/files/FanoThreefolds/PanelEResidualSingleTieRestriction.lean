module

public import MMP.AlgebraicGeometry.MMP.BasepointFree.TieBreakerNotInBaseLocus
import all MMP.AlgebraicGeometry.MMP.BasepointFree.TieBreakerRestriction
import all MMP.AlgebraicGeometry.MMP.BasepointFree.TieBreakerNotInBaseLocus

open AlgebraicGeometry CategoryTheory MMP.Mori
open MMP.FourfoldProofs.Km3aBpfRestrictionOntoProof
open MMP.FourfoldProofs.Km3aBpfDivisorNotInBaseLocusProof

public noncomputable section
namespace FanoThreefolds.PanelE

/-- At the actual first multiple, positivity of the test divisor and
membership of the component's generic image in the complete base imply
vanishing of all sections on the rounded component. -/
theorem singleTie_component_sectionless
    {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{0}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] {sX : X ⟶ Spec (.of k)}
    [QuasiCompact sX] {Y : Scheme.{0}} [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    {f : Y ⟶ X} {K D : Divisor X} {n l : ℕ} {F : Fin l → MMP.Mori.PrimeDivisor Y}
    {aj pj : Fin l → ℚ} {rj : Fin l → ℕ} {j : Fin l} {c : ℚ}
    (h : IsBasepointFreeTieBreaker sX n K 0 D 1 1 f F aj pj rj j c)
    {KY : Divisor Y} (can : KY.IsCanonicalDivisor (f ≫ sX) n)
    {dsafe : ∀ Z : irreducibleComponents Y, f (componentGenericPoint Y Z) ∉ D.supp}
    {D' : Divisor Y} (pull : D.IsPullback f dsafe D')
    (base : f (F j).genericPoint ∈ (D.baseLocus : Set X))
    (one : (Divisor.toQDivisor (D' - KY - Finsupp.single (F j) 1) +
      tieBreakerBoundary F (fun i => (rj i : ℚ)) aj pj j c).IsAmple) :
    Subsingleton (cohomologyOverField k ((F j).idealSheaf.subschemeι ≫ f ≫ sX)
      ((Scheme.Modules.pullback (F j).idealSheaf.subschemeι).obj
        (D' + (tieBreakerBoundary F (fun i => (rj i : ℚ)) aj pj j c).roundUp).divisorialSheaf) 0) := by
  classical
  let g := f ≫ sX
  let A := tieBreakerBoundary F (fun i => (rj i : ℚ)) aj pj j c
  letI : AlgebraicGeometry.IsProjectiveVariety k (f ≫ sX) := h.isProjectiveVariety
  obtain ⟨nY, _⟩ := h.isCrepantBoundary
  letI : IsIntegral Y := nY.1.toIsIntegral
  letI : IsProper f := h.isLogResolution.isProper
  have sm := h.isLogResolution.isSmoothScheme
  have snc : A.IsSNC g := isSNC_tieBreakerBoundary h.injective h.isSNC _ _ _ _ _
  have onto := surjective_restriction_of_isAmple g sm can D' (F j) snc one
  obtain ⟨effective, exceptional⟩ := h.isEffective_roundUp_tieBreakerBoundary
  have noS : A.roundUp.coeff (F j) = 0 := by
    rw [DivisorWithCoeffs.coeff_roundUp]
    rcases MMP.Mori.coeff_tieBreakerBoundary h.injective (fun i => (rj i : ℚ)) aj pj j c (F j)
      with zero | ⟨i, hi, eqc, _⟩
    · rw [show A.coeff (F j) = 0 from zero, Int.ceil_zero]
    · exact absurd (h.injective eqc) hi
  let V := cohomologyOverField k ((F j).idealSheaf.subschemeι ≫ g)
    ((Scheme.Modules.pullback (F j).idealSheaf.subschemeι).obj (D' + A.roundUp).divisorialSheaf) 0
  have every (v : V) : v = 0 := by
    obtain ⟨x, rfl⟩ := onto v
    let τ := (cohomologyOverFieldZeroLinearIso k g (D' + A.roundUp).divisorialSheaf).hom x
    exact restriction_eq_zero_of_mem g h.isProjectiveVariety.toIsVariety sm (F j)
      (D' + A.roundUp - Finsupp.single (F j) 1) _ (by abel) x
      ⟨τ.1, isDivisorialSection_sub_single_of_mem_baseLocus sX f h.isProperVariety.toIsVariety
        h.isProjectiveVariety.toIsVariety h.isLogResolution.isBirationalMorphism
        h.isCartier pull (MMP.Fourfold.isCartier_of_isSmoothScheme sm _)
        effective exceptional noS base τ⟩ rfl
  exact ⟨fun x y => (every x).trans (every y).symm⟩

end FanoThreefolds.PanelE
