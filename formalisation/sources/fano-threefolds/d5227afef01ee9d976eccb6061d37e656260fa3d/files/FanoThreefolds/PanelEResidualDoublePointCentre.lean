import FanoThreefolds.PanelEResidualLcCentre

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MMP.Mori

namespace FanoThreefolds.PanelE

/-- Select the reduced minimal centre and map its entire support into the given
closed base on the original scheme. The section extension and log discrepancy
conditions use the same closed immersion. -/
theorem doublePoint_exists_centre_over_base {X Y : Scheme.{0}} [IsIntegral Y]
    [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    (f : Y ⟶ X) (s : Y ⟶ Spec (.of ℂ)) (proj : IsProjectiveMorphism s)
    (I : X.IdealSheafData) {n : ℕ} {K D : Divisor Y} {B : QDivisor Y}
    (lc : IsLcPair s n K B) (eff : B.IsEffective) (cart : D.IsCartier)
    (amp : (Divisor.toQDivisor D - (Divisor.toQDivisor K + B)).IsAmple)
    (v : DivisorOver ℂ s) (disc : IsDiscrepancy s n K B v (-1))
    (within : (v.center : Set Y) ⊆ ((I.comap f).support : Set Y)) :
    ∃ (Q : Scheme.{0}) (i : Q ⟶ Y), IsIntegral Q ∧ IsNormal Q ∧ IsClosedImmersion i ∧
      Set.range (i ≫ f) ⊆ (I.support : Set X) ∧
      Function.Surjective (((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
        D.divisorialSheaf).val.app (op ⊤)) ∧
      (∃ F : DivisorOver ℂ s, MMP.Intersection.IsLogDiscrepancy s n B.toRDivisor F 0 ∧
        Set.range i = (F.center : Set Y)) ∧
      ∀ F : DivisorOver ℂ s, MMP.Intersection.IsLogDiscrepancy s n B.toRDivisor F 0 →
        (F.center : Set Y) ⊆ Set.range i → (F.center : Set Y) = Set.range i := by
  obtain ⟨W, sub, integral, normal, onto, witness, minimal⟩ :=
    exists_normal_minimal_centre_with_extension s proj lc eff cart amp v disc
  let Z : Closeds Y := ⟨(W : Set Y), W.isClosed⟩
  let J := Scheme.IdealSheafData.vanishingIdeal Z
  have image : Set.range J.subschemeι = (W : Set Y) :=
    J.range_subschemeι.trans (Scheme.IdealSheafData.coe_support_vanishingIdeal Z)
  refine ⟨J.subscheme, J.subschemeι, integral, normal, inferInstance, ?_, onto, witness, minimal⟩
  rintro _ ⟨z, rfl⟩
  have onW : J.subschemeι z ∈ (W : Set Y) := image ▸ (show J.subschemeι z ∈ Set.range J.subschemeι from ⟨z, rfl⟩)
  have h := within (sub onW)
  rwa [Scheme.IdealSheafData.support_comap] at h

end FanoThreefolds.PanelE
