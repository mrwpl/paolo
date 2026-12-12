import FanoThreefolds.NativeGenusNineConstructionAffineCover
import StacksFrontier.AlgebraicGeometry.Chow.AffineBundle.AffineSpaceBundleSmooth

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
universe u
namespace FanoThreefolds.PanelE.GenusNine.Transversal

/-- The primitive subscheme defined by the pinned Plücker kernel is smooth
of relative dimension six over its original field. -/
theorem ambient_smooth_dimension (k : Type u) [Field k] :
    SmoothOfRelativeDimension 6 ((lagrangianIdeal k).subschemeι ≫ projToSpecCoeff k 13) := by
  let _ : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{u} 6) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
      (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 6))
  apply IsZariskiLocalAtSource.of_iSup_eq_top (openChart k) (iSup_transversal_eq_top k)
  intro m
  let S := Spec (.of k)
  let A := AffineSpace (ULift.{u} (Fin 6)) S
  let base := (openChart k m).ι ≫ (lagrangianIdeal k).subschemeι ≫ projToSpecCoeff k 13
  obtain ⟨e, chart_over, _⟩ := exists_affine_chart_iso k m
  have factor : base = e.inv ≫ (A ↘ S) := by
    rw [← chart_over]
    simp [base]
  change SmoothOfRelativeDimension 6 base
  rw [factor]
  letI : SmoothOfRelativeDimension 6 (A ↘ S) := Stacks.Chow.smoothOfRelativeDimension_affineSpaceOver S 6
  exact smoothOfRelativeDimension_comp (n := 0) (m := 6) e.inv (A ↘ S)

theorem chart_integral (k : Type u) [Field k] (m : Fin 3 → Bool) :
    IsIntegral (openChart k m).toScheme := by
  obtain ⟨e, _, _⟩ := exists_affine_chart_iso k m
  let iso := AffineSpace.SpecIso (ULift.{u} (Fin 6)) (CommRingCat.of k)
  letI : IsIntegral (AffineSpace (ULift.{u} (Fin 6)) (Spec (.of k))) := IsIntegral.of_isIso iso.inv
  exact IsIntegral.of_isIso e.hom

end FanoThreefolds.PanelE.GenusNine.Transversal
