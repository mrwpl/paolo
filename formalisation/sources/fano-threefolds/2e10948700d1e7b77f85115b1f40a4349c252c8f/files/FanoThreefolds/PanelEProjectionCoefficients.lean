import Mathlib.AlgebraicGeometry.AffineScheme

open AlgebraicGeometry CategoryTheory Opposite
universe u
namespace FanoThreefolds.PanelE

/-- Constants on a target affine open via its original map to the ground field. -/
noncomputable abbrev projectionChartCoefficients {k : Type u} [Field k] {Y : Scheme.{u}}
    (p : Y ⟶ Spec (.of k)) (U : Y.Opens) : CommRingCat.of k ⟶ Γ(Y,U) :=
  (Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop ≫ Y.presheaf.map (homOfLE le_top).op

theorem projectionChartCoefficients_over {k : Type u} [Field k] {Y : Scheme.{u}}
    (p : Y ⟶ Spec (.of k)) (U : Y.Opens) :
    U.toSpecΓ ≫ Spec.map (projectionChartCoefficients p U) = U.ι ≫ p := by
  simp only [projectionChartCoefficients,Spec.map_comp,
    Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_top_assoc,Category.assoc,
    ← Scheme.toSpecΓ_naturality_assoc,toSpecΓ_SpecMap_ΓSpecIso_inv,Category.comp_id]

end FanoThreefolds.PanelE
