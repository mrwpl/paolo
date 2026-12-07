import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.AsymptoticRiemannRoch
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace FanoThreefolds.PanelE

universe u v

/-- Scalar extension of the complete spaces of sections preserves and reflects
nontriviality of the corresponding actual global-section groups. -/
theorem pointBase_sections_nontrivial_of_scalar_extension
    {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K]
    {X : Scheme.{u}} {Y : Scheme.{v}} (s : X ⟶ Spec (.of k)) (t : Y ⟶ Spec (.of K))
    (A : X.Modules) (B : Y.Modules)
    (e : K ⊗[k] ↑(globalSectionsOverField k s A) ≃ₗ[K] ↑(globalSectionsOverField K t B)) :
    Nontrivial Γ(A,⊤) ↔ Nontrivial Γ(B,⊤) := by
  change Nontrivial ↑(globalSectionsOverField k s A) ↔ Nontrivial ↑(globalSectionsOverField K t B)
  have reflected : Nontrivial (K ⊗[k] ↑(globalSectionsOverField k s A)) ↔
      Nontrivial ↑(globalSectionsOverField k s A) :=
    Module.FaithfullyFlat.nontrivial_tensorProduct_iff_right k K (N := ↑(globalSectionsOverField k s A))
  exact reflected.symm.trans e.toEquiv.nontrivial_congr

end FanoThreefolds.PanelE
