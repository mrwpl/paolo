module

public import MMP.AlgebraicGeometry.MMP.BasepointFree.TestDivisorAmple
import all MMP.AlgebraicGeometry.MMP.BasepointFree.TestDivisorAmple

open AlgebraicGeometry CategoryTheory MMP.Mori
open MMP.FourfoldProofs.Km3aBpfTestDivisorAmpleProof

public noncomputable section
namespace FanoThreefolds.PanelE

/-- Transfer the product's second-factor positivity to the exact rational
pullback chosen when the resolution weights were selected. -/
theorem singleTie_second_direction_pullback
    {k : Type} [Field k] {X Y : Scheme.{0}} [IsLocallyNoetherian X] [IsNormal X]
    [IsLocallyNoetherian Y] [IsNormal Y] (s : X ⟶ Spec (.of k)) (f : Y ⟶ X)
    [AlgebraicGeometry.IsVariety k s] [AlgebraicGeometry.IsVariety k (f ≫ s)] [IsDominant f]
    {D K : Divisor X} (cd : D.IsCartier) (ck : K.IsCartier)
    {dsafe : ∀ Z : irreducibleComponents Y, f (componentGenericPoint Y Z) ∉ D.supp}
    {D' : Divisor Y} (pd : D.IsPullback f dsafe D')
    {safe : ∀ Z : irreducibleComponents Y, f (componentGenericPoint Y Z) ∉
      ((1 : ℚ) • Divisor.toQDivisor D - Divisor.toQDivisor K - 0).supp}
    {B : QDivisor Y}
    (pb : ((1 : ℚ) • Divisor.toQDivisor D - Divisor.toQDivisor K - 0).IsPullback f safe B)
    (nef : (D - K + (-2 : ℤ) • D).IsNef k s) :
    (B - (2 : ℚ) • Divisor.toQDivisor D').IsNef k (f ≫ s) := by
  letI : IsIntegral Y := AlgebraicGeometry.IsVariety.toIsIntegral (k := k) (f := f ≫ s)
  letI : IsIntegral X := AlgebraicGeometry.IsVariety.toIsIntegral (k := k) (f := s)
  obtain ⟨V, eqV, pV⟩ := pb 1 (by decide) (D - K) (by simp [map_sub]) (cd.sub ck)
  have eqV' : Divisor.toQDivisor V = B := by simpa using eqV
  have pN := pd.zsmul cd (-2 : ℤ) (map_componentGenericPoint_notMem_supp f _)
  have pR := Divisor.IsPullback.add (cd.sub ck) (cd.zsmul (-2 : ℤ))
    (map_componentGenericPoint_notMem_supp f _) pV pN
  have cart := (cd.sub ck).add (cd.zsmul (-2 : ℤ))
  have pq := QDivisor.isPullback_toQDivisor cart (map_componentGenericPoint_notMem_supp f _) pR
  have v := isNef_of_isPullback (sV := f ≫ s) rfl ((QDivisor.isNef_toQDivisor_iff _ cart).mpr nef) pq
  have eqn : Divisor.toQDivisor (V + (-2 : ℤ) • D') = B - (2 : ℚ) • Divisor.toQDivisor D' := by
    rw [map_add, map_zsmul, eqV', ← Int.cast_smul_eq_zsmul ℚ]
    module
  rwa [eqn] at v

end FanoThreefolds.PanelE
