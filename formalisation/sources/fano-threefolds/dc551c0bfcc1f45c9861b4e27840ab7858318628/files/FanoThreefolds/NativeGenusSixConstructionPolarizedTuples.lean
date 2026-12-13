import StacksFrontier.AlgebraicGeometry.Constructions.ProjChartAlphaGluing
import StacksFrontier.AlgebraicGeometry.ProjectiveFromSections.Ratio

open AlgebraicGeometry CategoryTheory Opposite Stacks.ProjectiveFromSections
open Stacks.AlgebraicGeometry.ProjChartAlpha

universe u

namespace FanoThreefolds.PanelE.GenusSix.DirectionChart

/-- Two invertible sheaves with the same projective coordinate ratios on a common
cover are isomorphic, compatibly with every supplied homogeneous coordinate section. -/
theorem iso_of_common_chart_ratios {X : Scheme.{u}} {n : ℕ} (M N : X.Modules)
    [Stacks.Ample.IsInvertibleModule X M] [Stacks.Ample.IsInvertibleModule X N]
    (s : Fin (n + 1) → Γ(M,⊤)) (t : Fin (n + 1) → Γ(N,⊤))
    (U : Fin (n + 1) → X.Opens) (cover : TopologicalSpace.IsOpenCover U)
    (hs : ∀ a, U a ≤ nvCover s a) (ht : ∀ a, U a ≤ nvCover t a)
    (r : (a : Fin (n + 1)) → Fin (n + 1) → Γ(X,U a))
    (ss : ∀ a b, resT (U a) (s b) = r a b • resT (U a) (s a))
    (tt : ∀ a b, resT (U a) (t b) = r a b • resT (U a) (t a)) :
    ∃ e : M ≅ N, ∀ b, e.hom.app ⊤ (s b) = t b := by
  let I := ULift.{u} (Fin (n + 1))
  let m : I → Γ(M,⊤) := fun i => s i.down
  let v : I → Γ(N,⊤) := fun i => t i.down
  let W : I → X.Opens := fun i => U i.down
  have hM (i : I) : W i ≤ Stacks.NonvanishingOpen.nonvanishingOpen X M (m i) := hs i.down
  have hN (i : I) : W i ≤ Stacks.NonvanishingOpen.nonvanishingOpen X N (v i) := ht i.down
  have hcover : iSup W = ⊤ := by
    apply top_le_iff.mp
    intro x _
    obtain ⟨i, hi⟩ := cover.exists_mem x
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨(ULift.up i : I), hi⟩
  have matching : Matching m v W := fun i j =>
    ⟨r j.down i.down, ss j.down i.down, tt j.down i.down⟩
  exact ⟨glueIso m v W hM hN hcover matching, fun b =>
    glueIso_hom_app_top m v W hM hN hcover matching (ULift.up b : I)⟩

end FanoThreefolds.PanelE.GenusSix.DirectionChart
