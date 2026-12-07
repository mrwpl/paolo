import FanoThreefolds

open AlgebraicGeometry CategoryTheory TopologicalSpace MMP.Mori
open FanoThreefolds FanoThreefolds.PanelE
open scoped TensorProduct

universe u v w z

namespace FanoThreefolds.PanelE.Audit.DoubledCentre

attribute [local instance] FanoThreefolds.recognitionDivisorInvertible

private noncomputable abbrev sectionsIdeal {X : Scheme.{u}} (L : X.Modules)
    [Stacks.Ample.IsInvertibleModule X L] : X.IdealSheafData :=
  ⨆ t : Γ(L, ⊤), zeroScheme X L t

#check @threshold_order_of_original_section_ideal_schemeZero

example {X Y : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    (f : Y ⟶ X) (D : Divisor X) (cart : D.IsCartier)
    [Stacks.Ample.IsInvertibleModule X D.divisorialSheaf]
    (a : D.divisorialSubmodule ⊤) (ha : a ≠ 0)
    (avoid : ∀ Z : irreducibleComponents Y, f (componentGenericPoint Y Z) ∉ (D.zeroDivisor a ha).supp)
    (G : Divisor Y) (total : (D.zeroDivisor a ha).IsPullback f avoid G)
    (V : MMP.Mori.PrimeDivisor Y) (j : ℕ)
    (vanish : AlgebraicGeometry.IdealSheafData.stalk (zeroScheme X D.divisorialSheaf a)
      (f V.genericPoint) ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk (f V.genericPoint)) ^ j) :
    (j : ℤ) ≤ G.coeff V :=
  threshold_order_of_original_section_ideal_schemeZero D cart a ha total V j vanish

#check @complete_system_double_center_schemeZero

example {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    {p : X ⟶ Spec (.of k)} [Smooth p] [QuasiCompact p]
    {K D : Divisor X} {n : ℕ} {q : ℚ} (hn : 2 ≤ n)
    (datum : IsBasepointFreeDatum p n K 0 D q)
    (hasMember : ∃ a : D.divisorialSubmodule ⊤, a ≠ 0) (fixed : ¬ D.IsBasepointFree)
    (Z : IrreducibleCloseds X) (height : codimension Z = 3)
    (regular : MMP.Resolution.IsSmoothBlowup p
      (Scheme.IdealSheafData.vanishingIdeal (⟨(Z : Set X), Z.isClosed⟩ : Closeds X))) :
    letI := datum.isCartier.isInvertibleModule_divisorialSheaf
    (2 : ℕ∞) ≤ MMP.Resolution.multAt (sectionsIdeal D.divisorialSheaf) Z.isIrreducible.genericPoint →
      ∃ (t : ℚ) (a b : D.divisorialSubmodule ⊤) (ha : a ≠ 0) (hb : b ≠ 0),
        let B := (t / 2) • Divisor.toQDivisor (D.zeroDivisor a ha + D.zeroDivisor b hb)
        0 < t ∧ t ≤ 3 / 2 ∧ IsLcPair p n K B ∧
          ∃ v : DivisorOver k p, IsDiscrepancy p n K B v (-1) ∧
            (v.center : Set X) ⊆ (D.baseLocus : Set X) :=
  complete_system_double_center_schemeZero hn datum hasMember fixed Z height regular

#check @PointProjAtlas.exists_localizedScalarExtension

example {E : Type u} [Field E] {K : Type v} [Field K] [Algebra E K]
    {R S : Type w} [CommRing R] [CommRing S] [Algebra E R] [Algebra E S]
    [Algebra R S] [IsScalarTower E R S]
    {T W : Type z} [CommRing T] [CommRing W] [Algebra K T] [Algebra K W]
    [Algebra T W] [IsScalarTower K T W]
    (a : R) (b : T) [IsLocalization.Away a S] [IsLocalization.Away b W]
    (base : K ⊗[E] R ≃ₐ[K] T) (pivot : base (1 ⊗ₜ[E] a) = b) :
    ∃ equiv : K ⊗[E] S ≃ₐ[K] W, ∀ (c : K) (r : R),
      equiv (c ⊗ₜ[E] algebraMap R S r) = algebraMap T W (base (c ⊗ₜ[E] r)) :=
  PointProjAtlas.exists_localizedScalarExtension a b base pivot

#check @smallAmple_generator_descends

example {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    [Module.FaithfullyFlat R S] {L : Type w} {N : Type z}
    [AddCommGroup L] [Module R L] [AddCommGroup N] [Module S N]
    (t : L) (base : S ⊗[R] L ≃ₗ[S] N)
    (generator : Function.Bijective (fun s : S => s • base (1 ⊗ₜ[R] t))) :
    Function.Bijective (fun r : R => r • t) :=
  smallAmple_generator_descends t base generator

end FanoThreefolds.PanelE.Audit.DoubledCentre

#print axioms FanoThreefolds.PanelE.threshold_order_of_original_section_ideal_schemeZero
#print axioms FanoThreefolds.PanelE.threshold_lc_average_le_three_halves_schemeZero
#print axioms FanoThreefolds.PanelE.resolved_system_double_center_schemeZero
#print axioms FanoThreefolds.PanelE.complete_system_double_center_schemeZero
#print axioms FanoThreefolds.PanelE.PointProjAtlas.exists_localizedScalarExtension
#print axioms FanoThreefolds.PanelE.PointProjAtlas.exists_overlapScalarExtension
#print axioms FanoThreefolds.PanelE.smallAmple_generator_descends
#print axioms FanoThreefolds.PanelE.smallAmple_trivial_line_chart_basis
#print axioms FanoThreefolds.PanelE.smallAmple_isIso_of_affine_sections
#print axioms FanoThreefolds.PanelE.residualSmallAmple_trivial_of_single_mixed_line
#print axioms FanoThreefolds.PanelE.smallAmplePivot_open
#print axioms FanoThreefolds.PanelE.smallAmpleHyperplaneDualFrame_transition
