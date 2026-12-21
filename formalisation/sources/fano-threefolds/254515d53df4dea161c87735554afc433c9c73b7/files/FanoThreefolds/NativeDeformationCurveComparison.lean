import FanoThreefolds.NativeDeformationFanoExtension
import FanoThreefolds.NativeDeformationChartsFromExtensions

open AlgebraicGeometry CategoryTheory
universe u
namespace FanoThreefolds.PanelF.Claude20261208
open FanoThreefolds.PanelF.API20261208

/-- On every closed curve in an actual family both integral divisibility and
Picard rank compare using extension from the original rational Fano fibre. -/
theorem curveComparison_of_fano_families {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] :
  ∀ (B : Scheme.{u}) (b : B ⟶ Spec (.of k)) (D : FanoFamily B b),
    LocallyOfFiniteType b → QuasiCompact b →
    ∀ C : TopologicalSpace.IrreducibleCloseds B, topologicalKrullDim (C : Set B) = 1 →
    ∀ x y : Spec (.of k) ⟶ B, x ≫ b = 𝟙 _ → y ≫ b = 𝟙 _ →
      x (IsLocalRing.closedPoint k) ∈ (C : Set B) →
      y (IsLocalRing.closedPoint k) ∈ (C : Set B) →
      (Module.rank ℤ (fiberObject D.f y).obj.picardGroup).toENat ≤
          (Module.rank ℤ (fiberObject D.f x).obj.picardGroup).toENat ∧
        ∀ n : ℤ, AnticanonicalDivisible (fiberObject D.f y) n →
          AnticanonicalDivisible (fiberObject D.f x) n := by
  apply curveComparison_of_affine_extensions
  intro A _ _ b D φ hφ hy
  exact finite_picard_extensions_of_fano D φ hφ hy

end FanoThreefolds.PanelF.Claude20261208
