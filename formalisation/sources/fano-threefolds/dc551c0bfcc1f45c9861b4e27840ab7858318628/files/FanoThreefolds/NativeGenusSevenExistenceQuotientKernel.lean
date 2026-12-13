module

public import Mathlib.RingTheory.Ideal.Quotient.Operations

namespace FanoThreefolds.PanelE.GenusSeven.Existence

/-- Imposing the images of equations after a surjection adds their ideal to
the kernel of the original surjection. -/
public theorem quotientKernel_of_rows {A B ι : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (onto : Function.Surjective φ) (r : ι → A) :
    RingHom.ker ((Ideal.Quotient.mk (Ideal.span (Set.range (fun i => φ (r i))))).comp φ) =
      RingHom.ker φ ⊔ Ideal.span (Set.range r) := by
  have row : (Ideal.span (Set.range r)).map φ = Ideal.span (Set.range (fun i => φ (r i))) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  rw [← RingHom.comap_ker, Ideal.mk_ker, ← row]
  exact (Ideal.comap_map_of_surjective' φ onto (Ideal.span (Set.range r))).trans (sup_comm _ _)

end FanoThreefolds.PanelE.GenusSeven.Existence
