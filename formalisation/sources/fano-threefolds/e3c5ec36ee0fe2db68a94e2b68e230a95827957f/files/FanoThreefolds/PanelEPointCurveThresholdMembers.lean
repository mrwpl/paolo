module

public import FanoThreefolds.PanelEPointCurveThresholdBertini
public import FanoThreefolds.PanelEPointCurveThresholdResidual
public import MMP.AlgebraicGeometry.MMP.BasepointFree.ProofData
import all MMP.AlgebraicGeometry.Singularities.Bertini.GeneralMemberSNC

open AlgebraicGeometry CategoryTheory MMP.Mori Classical
public noncomputable section
universe u
namespace FanoThreefolds.PanelE

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [IsIntegral X]
  {sX : X ⟶ Spec (.of k)} [QuasiCompact sX]
  {Y : Scheme.{u}} [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] {f : Y ⟶ X}
  {K D : Divisor X} {Δ : QDivisor X} {n m l : ℕ} {a : ℚ}
  {F : Fin l → MMP.Mori.PrimeDivisor Y} {aj pj : Fin l → ℚ} {rj : Fin l → ℕ}

/-- Two actual original members on an adapted resolution. Their pullbacks
have the specified common fixed part, reduced residual parts with mutually
disjoint prime sets, and simultaneous SNC with all adapted primes. -/
theorem resolved_system_two_original_snc_members
    (h : IsBasepointFreeAdaptedResolution sX n K Δ D a m f F aj pj rj) :
    let R : Divisor Y := ∑ j, Finsupp.single (F j) (rj j : ℤ)
    let S := Finset.univ.image F
    ∃ (s t : (m • D).divisorialSubmodule ⊤) (hs : s ≠ 0) (ht : t ≠ 0)
      (bs : ∀ Z : irreducibleComponents Y, f (componentGenericPoint Y Z) ∉
        ((m • D).zeroDivisor s hs).supp)
      (bt : ∀ Z : irreducibleComponents Y, f (componentGenericPoint Y Z) ∉
        ((m • D).zeroDivisor t ht).supp)
      (T U : Finset (MMP.Mori.PrimeDivisor Y)),
      ((m • D).zeroDivisor s hs).IsPullback f bs ((∑ E ∈ T, Finsupp.single E (1 : ℤ)) + R) ∧
      ((m • D).zeroDivisor t ht).IsPullback f bt ((∑ E ∈ U, Finsupp.single E (1 : ℤ)) + R) ∧
      Disjoint T S ∧ Disjoint U (T ∪ S) ∧
      DivisorWithCoeffs.IsSNC (f ≫ sX) (∑ E ∈ U ∪ (T ∪ S), Finsupp.single E (1 : ℤ)) := by
  classical
  intro R S
  let V := m • D
  have cart : V.IsCartier := h.isCartier.nsmul m
  letI : IsDominant f := h.isLogResolution.isBirationalMorphism.isDominant
  have variety := ((MMP.Mori.isProjectiveVariety_iff k (f ≫ sX)).mp h.isProjectiveVariety).1
  letI : IsIntegral Y := variety.toIsIntegral
  letI : LocallyOfFiniteType (f ≫ sX) := variety.toLocallyOfFiniteType
  letI : LocallyOfFinitePresentation (f ≫ sX) :=
    (LocallyOfFinitePresentation.iff_locallyOfFiniteType (f := f ≫ sX)).mpr
      variety.toLocallyOfFiniteType
  have smoothComposite : IsSmoothVariety k (f ≫ sX) :=
    { toIsVariety := variety
      toSmooth := Scheme.Hom.smoothLocus_eq_top_iff.mp (by
        rw [← smoothLocus_eq_smoothLocus]
        exact h.isLogResolution.toIsSmoothResolution.isSmoothScheme) }
  letI : Y.Over (Spec (.of k)) := ⟨f ≫ sX⟩
  letI : IsSmoothVariety k (Y ↘ Spec (.of k)) := smoothComposite
  have safe : ∀ Z : irreducibleComponents Y, f (componentGenericPoint Y Z) ∉ V.supp :=
    fun Z => MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant f _ Z
  let H := V.pullback cart safe
  have pulled : V.IsPullback f safe H := Divisor.isPullback_pullback cart safe
  have zcart (s : V.divisorialSubmodule ⊤) (hs : s ≠ 0) : (V.zeroDivisor s hs).IsCartier := by
    rw [Divisor.zeroDivisor_eq]
    exact (Divisor.isCartier_principalDivisor _).add cart
  have fixed (s : V.divisorialSubmodule ⊤) (hs : pullSec f cart pulled s ≠ 0) :
      R ≤ H.zeroDivisor (pullSec f cart pulled s) hs := by
    have ns : s ≠ 0 := fun e => hs ((congrArg (pullSec f cart pulled) e).trans
      (map_zero (pullSec f cart pulled)))
    obtain ⟨b, Z, pZ, le⟩ := h.le_zeroDivisor s ns
    obtain ⟨_, p⟩ := isPullback_zeroDivisor_pullSec f cart pulled s ns b
    exact (pZ.eq (zcart s ns) p) ▸ le
  let M := H - R
  let r : V.divisorialSubmodule ⊤ →+ M.divisorialSubmodule ⊤ :=
    thresholdResidualMap f cart pulled R fixed
  have free (y : Y) : ∃ (s : V.divisorialSubmodule ⊤) (hs : r s ≠ 0),
      y ∉ (M.zeroDivisor (r s) hs).supp := by
    obtain ⟨s, ns, b, Z, pZ, hy⟩ := h.exists_notMem_supp y
    obtain ⟨hr, p⟩ := thresholdResidualMap_zeroDivisor f cart pulled R fixed s ns b
    refine ⟨s, hr, ?_⟩
    have zd : Z = M.zeroDivisor (r s) hr + R := pZ.eq (zcart s ns) p
    change y ∉ ((Z - R).supp : Set Y) at hy
    rwa [zd, add_sub_cancel_right] at hy
  choose sectionAt live avoids using free
  let O (y : Y) : Y.Opens := (M.zeroDivisor (r (sectionAt y)) (live y)).supp.compl
  obtain ⟨I, covers⟩ := isCompact_univ.elim_finite_subcover (fun y => (O y : Set Y))
    (fun y => (O y).isOpen) (fun y _ => Set.mem_iUnion.mpr ⟨y, avoids y⟩)
  let original (i : I) := sectionAt i.1
  let res (i : I) := r (original i)
  have hr (y : Y) : ∃ (i : I) (hi : res i ≠ 0), y ∉ (M.zeroDivisor (res i) hi).supp := by
    obtain ⟨w, hw, hy⟩ := Set.mem_iUnion₂.mp (covers (Set.mem_univ y))
    exact ⟨⟨w, hw⟩, live w, hy⟩
  have mc : M.IsCartier := MMP.Mori.isCartier_of_forall_exists_notMem_supp res hr
  have ssum : (∑ E ∈ S, Finsupp.single E (1 : ℤ)) = ∑ j, Finsupp.single (F j) (1 : ℤ) :=
    Finset.sum_image fun _ _ _ _ eq => h.injective eq
  have hS : DivisorWithCoeffs.IsSNC (Y ↘ Spec (.of k)) (∑ E ∈ S, Finsupp.single E (1 : ℤ)) :=
    ssum.symm ▸ h.isSNC
  obtain ⟨c, d, hc, hd, T, U, eT, eU, disT, disU, snc⟩ :=
    two_residual_snc_members (k := k) (Y := Y) M mc res hr S hS
  have descend (v : I → k)
      (hv : (∑ i, scalarsToGlobalSections k (f ≫ sX) (v i) • res i) ≠ 0)
      (T' : Finset (MMP.Mori.PrimeDivisor Y))
      (eqT : M.zeroDivisor _ hv = ∑ E ∈ T', Finsupp.single E (1 : ℤ)) :
      ∃ (s : V.divisorialSubmodule ⊤) (ns : s ≠ 0)
        (bs : ∀ Z : irreducibleComponents Y, f (componentGenericPoint Y Z) ∉
          (V.zeroDivisor s ns).supp),
        (V.zeroDivisor s ns).IsPullback f bs ((∑ E ∈ T', Finsupp.single E (1 : ℤ)) + R) := by
    let s : V.divisorialSubmodule ⊤ := ∑ i, scalarsToGlobalSections k sX (v i) • original i
    have total : r s = ∑ i, scalarsToGlobalSections k (f ≫ sX) (v i) • res i := by
      dsimp only [s]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ =>
        thresholdResidualMap_field_smul f cart pulled R fixed sX (v i) (original i)
    have ns : s ≠ 0 := fun e => hv (total.symm.trans ((congrArg r e).trans (map_zero r)))
    let bs := fun Z => MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant f
      (V.zeroDivisor s ns) Z
    obtain ⟨nz, pz⟩ := thresholdResidualMap_zeroDivisor f cart pulled R fixed s ns bs
    have compare (x : M.divisorialSubmodule ⊤) (nx : x ≠ 0)
        (same : x = ∑ i, scalarsToGlobalSections k (f ≫ sX) (v i) • res i) :
        M.zeroDivisor x nx = ∑ E ∈ T', Finsupp.single E (1 : ℤ) := by
      subst x
      exact eqT
    have z := compare (r s) nz total
    exact ⟨s, ns, bs, (congrArg (fun W : Divisor Y =>
      (V.zeroDivisor s ns).IsPullback f bs (W + R)) z).mp pz⟩
  obtain ⟨s, ns, bs, ps⟩ := descend c hc T eT
  obtain ⟨t, nt, bt, pt⟩ := descend d hd U eU
  exact ⟨s, t, ns, nt, bs, bt, T, U, ps, pt, disT, disU, snc⟩

end FanoThreefolds.PanelE
