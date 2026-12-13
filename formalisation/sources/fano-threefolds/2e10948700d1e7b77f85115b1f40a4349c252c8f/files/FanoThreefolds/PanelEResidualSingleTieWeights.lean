module

public import MMP.AlgebraicGeometry.MMP.BasepointFree.TieBreaker
public import MMP.AlgebraicGeometry.MMP.BasepointFree.TestDivisorAmple
import all MMP.AlgebraicGeometry.MMP.BasepointFree.TieBreaker
import all MMP.AlgebraicGeometry.MMP.BasepointFree.TestDivisorAmple
import all MMP.AlgebraicGeometry.Positivity.AmplePerturbation

open AlgebraicGeometry CategoryTheory MMP.Mori
open MMP.FourfoldProofs.Km3aBpfThresholdProof
open MMP.FourfoldProofs.Km3aBpfTestDivisorAmpleProof

public noncomputable section
namespace FanoThreefolds.PanelE

theorem singleTie_ample_add_nef {k : Type} [Field k] {Y : Scheme.{0}}
    (g : Y ⟶ Spec (.of k)) [AlgebraicGeometry.IsProjectiveVariety k g]
    [IsNormal Y] [IsLocallyNoetherian Y] [CompactSpace Y] [QuasiCompact g]
    {A N : QDivisor Y} (amp : A.IsAmple) (nef : N.IsNef k g) : (A + N).IsAmple := by
  apply QDivisor.isAmple_of_numericallyEquivalent_add_sum_of_isNef g (Finset.univ : Finset Unit)
    (fun _ => N) amp (fun _ _ => nef)
  have cart := ((QDivisor.isNef_and_isBig_of_isAmple g amp).1.add nef).1
  simpa using (QDivisor.NumericallyEquivalent.refl (k := k) (sX := g) cart)

/-- Keep a specified fraction of the original ample pullback after selecting
the unique tie. The same perturbed weights appear in both conclusions. -/
theorem exists_singleTie_preserving_eighth
    {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] {sX : X ⟶ Spec (.of k)} [QuasiCompact sX]
    {n m l : ℕ} {K D : Divisor X} {Δ : QDivisor X} {a : ℚ}
    {Y : Scheme.{0}} [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] {f : Y ⟶ X}
    {F : Fin l → MMP.Mori.PrimeDivisor Y} {aj pj : Fin l → ℚ} {rj : Fin l → ℕ}
    (h : IsBasepointFreeAdaptedResolution sX n K Δ D a m f F aj pj rj)
    (nonfree : ¬ (m • D).IsBasepointFree) :
    ∃ (p : Fin l → ℚ) (j : Fin l) (c : ℚ),
      IsBasepointFreeTieBreaker sX n K Δ D a m f F aj p rj j c ∧
      ∃ (safe : ∀ Z : irreducibleComponents Y, f (componentGenericPoint Y Z) ∉
          (a • Divisor.toQDivisor D - Divisor.toQDivisor K - Δ).supp) (B : QDivisor Y),
        (a • Divisor.toQDivisor D - Divisor.toQDivisor K - Δ).IsPullback f safe B ∧
        ((8 : ℚ)⁻¹ • B - ∑ i, Finsupp.single (F i) (p i)).IsAmple := by
  classical
  letI : AlgebraicGeometry.IsProjectiveVariety k (f ≫ sX) := h.isProjectiveVariety
  letI : AlgebraicGeometry.IsProperVariety k sX := h.isProperVariety
  obtain ⟨safe, B, pull, ample⟩ := h.isAmple
  have nefB : B.IsNef k (f ≫ sX) := isNef_of_isPullback rfl h.isNef_sub pull
  let β (i : Fin l) := (8 : ℚ)⁻¹ * pj i
  have positive (i : Fin l) : 0 < β i := mul_pos (by norm_num) (h.pos_p i)
  have below (i : Fin l) : β i < 1 + aj i := by
    dsimp [β]
    linarith [h.pos_p i, h.lt_one_add i]
  let H : QDivisor Y := (8 : ℚ)⁻¹ • B - ∑ i, Finsupp.single (F i) (β i)
  have hH : H.IsAmple := by
    have eqH : H = (8 : ℚ)⁻¹ • (B - ∑ i, Finsupp.single (F i) (pj i)) := by
      simp only [H, β, smul_sub, Finset.smul_sum, Finsupp.smul_single, smul_eq_mul]
    rw [eqH]
    exact MMP.FourfoldProofs.Km3aAmplePerturbationProof.isAmple_inv_natCast_smul
      ample (b := 8) (by decide)
  obtain ⟨j, mem, least⟩ := (Finset.univ.filter fun i => 0 < (rj i : ℚ)).exists_min_image
    (fun i => (1 + aj i - β i) / rj i)
    (let ⟨z, hz⟩ := exists_pos_of_not_isBasepointFree h nonfree; ⟨z, by simpa using hz⟩)
  have rpos : (0 : ℚ) < rj j := (Finset.mem_filter.1 mem).2
  let J : QDivisor Y := Divisor.toQDivisor (Finsupp.single (F j) 1)
  have jcart : J.IsQCartier := QDivisor.isQCartier_toQDivisor
    (MMP.Threefold.Mori.isCartier_single_of_isSmoothScheme h.isLogResolution.isSmoothScheme (F j))
  obtain ⟨ε, epos, nearby⟩ := QDivisor.exists_pos_forall_isAmple_add_sum_smul (f ≫ sX)
    (fun _ : Unit => J) hH (fun _ => jcart)
  obtain ⟨η, hη, limit⟩ := exists_rat_btwn (show (0 : ℝ) < min ε (1 + aj j - β j : ℚ) from
    lt_min epos (by exact_mod_cast sub_pos.2 (below j)))
  have ηpos : (0 : ℚ) < η := by exact_mod_cast hη
  have ηlt : η < 1 + aj j - β j := by exact_mod_cast limit.trans_le (min_le_right _ _)
  let p : Fin l → ℚ := β + Pi.single j η
  have shifted : ((8 : ℚ)⁻¹ • B - ∑ i, Finsupp.single (F i) (p i)).IsAmple := by
    have shift := nearby (fun _ => -η) fun _ => by
      rw [Rat.cast_neg, abs_neg, abs_of_pos hη]
      exact limit.trans_le (min_le_left _ _)
    dsimp only [p]
    rw [sum_single_add_piSingle, ← sub_sub]
    simpa [H, J, neg_smul, ← sub_eq_add_neg] using shift
  have hQ := MMP.Fourfold.isQCartier_of_isSmoothScheme h.isLogResolution.isSmoothScheme
  have remaining : ((7 / 8 : ℚ) • B).IsNef k (f ≫ sX) := by
    refine ⟨hQ _, fun C i _ _ _ hd => ?_⟩
    rw [MMP.Fourfold.intersectionNumber_smul (f ≫ sX) i hd.le B nefB.1 (7 / 8 : ℚ) (hQ _)]
    exact mul_nonneg (by norm_num) (nefB.2 C i hd)
  have full : (B - ∑ i, Finsupp.single (F i) (p i)).IsAmple := by
    have eqFull : B - ∑ i, Finsupp.single (F i) (p i) =
        ((8 : ℚ)⁻¹ • B - ∑ i, Finsupp.single (F i) (p i)) + (7 / 8 : ℚ) • B := by module
    rw [eqFull]
    exact singleTie_ample_add_nef (f ≫ sX) shifted remaining
  let c := (1 + aj j - β j - η) / rj j
  have strict := div_mul_lt_one_add_sub (b := aj) (r := fun i => (rj i : ℚ)) below
    (fun i => Nat.cast_nonneg _) rpos (fun i hr => least i (by simpa using hr)) ηpos
  refine ⟨p, j, c, ?_, safe, B, pull, shifted⟩
  refine ⟨{ h with pos_p := ?_, lt_one_add := ?_, isAmple := ⟨safe, B, pull, full⟩ },
    div_pos (by linarith) rpos, by exact_mod_cast rpos, ?_, ?_⟩
  · intro i
    dsimp only [p]
    rw [Pi.add_apply, Pi.single_apply]
    split_ifs <;> linarith [positive i]
  · intro i
    rcases eq_or_ne i j with rfl | hij
    · simp only [p, Pi.add_apply, Pi.single_eq_same]
      linarith
    · simpa [p, Pi.single_eq_of_ne hij] using below i
  · dsimp only [p, c]
    rw [Pi.add_apply, Pi.single_eq_same, neg_mul, div_mul_cancel₀ _ rpos.ne']
    ring
  · intro i hi
    simp only [p, Pi.add_apply, Pi.single_eq_of_ne hi, add_zero, c]
    linarith [strict i]

end FanoThreefolds.PanelE
