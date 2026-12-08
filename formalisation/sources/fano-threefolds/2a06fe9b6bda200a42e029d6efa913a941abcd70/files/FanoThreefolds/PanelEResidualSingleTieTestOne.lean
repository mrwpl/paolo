module

public import FanoThreefolds.PanelEResidualSingleTieWeights
public import MMP.AlgebraicGeometry.MMP.BasepointFree.TieBreakerRestriction
import all MMP.AlgebraicGeometry.MMP.BasepointFree.TestDivisorAmple
import all MMP.AlgebraicGeometry.MMP.BasepointFree.TieBreakerRestriction

open AlgebraicGeometry CategoryTheory MMP.Mori
open MMP.FourfoldProofs.Km3aBpfTestDivisorAmpleProof

public noncomputable section
namespace FanoThreefolds.PanelE

/-- At degree one, the extra positivity needed on the supplied product
is the nefness of the pullback of the second factor's twice-hyperplane class. -/
theorem singleTie_test_one_ample
    {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] {sX : X ⟶ Spec (.of k)} [QuasiCompact sX]
    {n l : ℕ} {K D : Divisor X} {Y : Scheme.{0}} [IsLocallyNoetherian Y]
    [IsNormal Y] [CompactSpace Y] {f : Y ⟶ X} {F : Fin l → MMP.Mori.PrimeDivisor Y}
    {aj pj : Fin l → ℚ} {rj : Fin l → ℕ} {j : Fin l} {c : ℚ}
    (h : IsBasepointFreeTieBreaker sX n K 0 D 1 1 f F aj pj rj j c) (cap : c ≤ 3 / 2)
    {KY : Divisor Y} (can : KY.IsCanonicalDivisor (f ≫ sX) n)
    {dsafe : ∀ Z : irreducibleComponents Y, f (componentGenericPoint Y Z) ∉ D.supp}
    {D' : Divisor Y} (pD : D.IsPullback f dsafe D')
    {safe : ∀ Z : irreducibleComponents Y, f (componentGenericPoint Y Z) ∉
      ((1 : ℚ) • Divisor.toQDivisor D - Divisor.toQDivisor K - 0).supp}
    {B : QDivisor Y}
    (pB : ((1 : ℚ) • Divisor.toQDivisor D - Divisor.toQDivisor K - 0).IsPullback f safe B)
    (small : ((8 : ℚ)⁻¹ • B - ∑ i, Finsupp.single (F i) (pj i)).IsAmple)
    (secondFactor : (B - (2 : ℚ) • Divisor.toQDivisor D').IsNef k (f ≫ sX)) :
    (Divisor.toQDivisor (D' - KY - Finsupp.single (F j) 1) +
      tieBreakerBoundary F (fun i => (rj i : ℚ)) aj pj j c).IsAmple := by
  classical
  let g := f ≫ sX
  letI : AlgebraicGeometry.IsProjectiveVariety k (f ≫ sX) := h.isProjectiveVariety
  letI : AlgebraicGeometry.IsProperVariety k sX := h.isProperVariety
  obtain ⟨normalY, _⟩ := h.isCrepantBoundary
  letI : IsIntegral Y := normalY.1.toIsIntegral
  letI : IsDominant f := h.isLogResolution.isBirationalMorphism.isDominant
  have sm := h.isLogResolution.isSmoothScheme
  have hQ : ∀ L : QDivisor Y, L.IsQCartier := MMP.Fourfold.isQCartier_of_isSmoothScheme sm
  let d := Divisor.toQDivisor D'
  let R : Divisor Y := (1 : ℕ) • D' - ∑ i, Finsupp.single (F i) (rj i : ℤ)
  let H : QDivisor Y := (8 : ℚ)⁻¹ • B - ∑ i, Finsupp.single (F i) (pj i)
  let N : QDivisor Y := (7 / 8 : ℚ) • (B - (2 : ℚ) • d) +
    (7 / 4 - c) • d + c • Divisor.toQDivisor R
  let T : QDivisor Y := d - Divisor.toQDivisor KY +
    ∑ i, Finsupp.single (F i) (-c * (rj i : ℚ) + aj i - pj i)
  let Z : QDivisor Y := (1 : ℚ) • d - B - Divisor.toQDivisor KY +
    ∑ i, Finsupp.single (F i) (aj i)
  have nd : d.IsNef k g := isNef_of_isPullback rfl
    ((QDivisor.isNef_toQDivisor_iff D h.isCartier).mpr h.isNef)
    (QDivisor.isPullback_toQDivisor h.isCartier (map_componentGenericPoint_notMem_supp f _) pD)
  have nr : (Divisor.toQDivisor R).IsNef k g := by
    have p := pD.zsmul h.isCartier ((1 : ℕ) : ℤ) (map_componentGenericPoint_notMem_supp f _)
    rw [natCast_zsmul] at p
    exact isNef_sub_of_forall_exists_notMem_supp (MMP.Fourfold.isCartier_of_isSmoothScheme sm)
      (h.isCartier.nsmul 1)
      (p.of_eq (natCast_zsmul D 1) (hB₂ := map_componentGenericPoint_notMem_supp f _))
      _ h.le_zeroDivisor h.exists_notMem_supp
  have smulNef {U : QDivisor Y} (p : U.IsNef k g) (q : ℚ) (pos : 0 ≤ q) :
      (q • U).IsNef k g := by
    refine ⟨hQ _, fun C i _ _ _ hd => ?_⟩
    rw [MMP.Fourfold.intersectionNumber_smul g i hd.le U p.1 q (hQ _)]
    exact mul_nonneg pos (p.2 C i hd)
  have nefN : N.IsNef k g := ((smulNef secondFactor (7 / 8) (by norm_num)).add
    (smulNef nd (7 / 4 - c) (by linarith))).add (smulNef nr c h.pos_c.le)
  have fixedSum : (∑ i, Finsupp.single (F i) (-c * (rj i : ℚ) + aj i - pj i) : QDivisor Y) =
      ∑ i, Finsupp.single (F i) (aj i) - ∑ i, Finsupp.single (F i) (pj i) -
        c • ∑ i, Finsupp.single (F i) (rj i : ℚ) := by
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.smul_single, ← Finsupp.single_sub, ← Finsupp.single_sub, smul_eq_mul]
    congr 1
    ring
  have mclass : Divisor.toQDivisor R =
      d - ∑ i, Finsupp.single (F i) (rj i : ℚ) := by
    simp only [R, one_nsmul, map_sub, map_sum, d]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ext P
    change ((Finsupp.single (F i) (rj i : ℤ) : Divisor Y) P : ℚ) =
      (Finsupp.single (F i) (rj i : ℚ) : QDivisor Y) P
    rw [Finsupp.single_apply, Finsupp.single_apply]
    split_ifs <;> simp
  have decomposition : T = (H + N) + Z := by
    dsimp only [T, H, N, Z]
    rw [fixedSum, mclass]
    module
  have nequiv : T.NumericallyEquivalent k g (H + N) := by
    refine ⟨hQ _, hQ _, fun C i _ _ _ hd => ?_⟩
    rw [← intersectionLinearMap_apply g i hd.le hQ T (hQ _),
      ← intersectionLinearMap_apply g i hd.le hQ (H + N) (hQ _), decomposition, map_add,
      intersectionLinearMap_apply g i hd.le hQ Z (hQ _),
      intersectionNumber_pullback_sub_canonical_eq_zero h.toIsBasepointFreeAdaptedResolution
        can pD pB C i hd, add_zero]
  have ampleT : T.IsAmple := QDivisor.isAmple_of_numericallyEquivalent_add_sum_of_isNef
    g (Finset.univ : Finset Unit) (fun _ => N) small (fun _ _ => nefN) (by simpa [H] using nequiv)
  have ident := MMP.FourfoldProofs.Km3aBpfRestrictionOntoProof.testDivisor_eq_toQDivisor_add_tieBreakerBoundary
    F (fun i => (rj i : ℚ)) aj pj j c h.eq_neg_one (1 : ℤ) D' KY
  have eqT : T = Divisor.toQDivisor (D' - KY - Finsupp.single (F j) 1) +
      tieBreakerBoundary F (fun i => (rj i : ℚ)) aj pj j c := by simpa [T, d] using ident
  exact eqT ▸ ampleT

end FanoThreefolds.PanelE
