module

public import Mathlib.AlgebraicGeometry.AffineScheme

open AlgebraicGeometry CategoryTheory
universe u v

namespace FanoThreefolds.PanelE.GenusSeven.Existence

/-- The basic open of a section is tested by the prime associated to the actual point
of the affine open. -/
public theorem mem_chart_basicOpen_iff {X : Scheme.{u}} {V : X.Opens}
    (hV : IsAffineOpen V) (z : V) (s : Γ(X, V)) :
    z.1 ∈ X.basicOpen s ↔ s ∉ (hV.primeIdealOf z).asIdeal := by
  have e : hV.primeIdealOf z ∈ hV.fromSpec ⁻¹ᵁ X.basicOpen s ↔ s ∉ (hV.primeIdealOf z).asIdeal := by
    rw [hV.fromSpec_preimage_basicOpen]
    exact PrimeSpectrum.mem_basicOpen s _
  change hV.fromSpec (hV.primeIdealOf z) ∈ X.basicOpen s ↔ _ at e
  rwa [hV.fromSpec_primeIdealOf] at e

/-- Under the actual coefficient homomorphism of an affine chart, the chart prime
contracts to the image of the point in the affine base. -/
public theorem affineChartPrime_contraction {A : Type u} [CommRing A] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of A)) (V : X.Opens) (hV : IsAffineOpen V)
    (x : X) (hx : x ∈ V) :
    PrimeSpectrum.comap ((f.appLE ⊤ V le_top).hom.comp (Scheme.ΓSpecIso (.of A)).inv.hom)
      (hV.primeIdealOf ⟨x, hx⟩) = f x := by
  let Y := Spec (CommRingCat.of A)
  let z : (⊤ : Y.Opens) := ⟨f x, trivial⟩
  have chart : PrimeSpectrum.comap (f.appLE ⊤ V le_top).hom (hV.primeIdealOf ⟨x, hx⟩) =
      (isAffineOpen_top Y).primeIdealOf z :=
    IsAffineOpen.comap_primeIdealOf_appLE (f := f) (x := x) ⊤ (isAffineOpen_top Y) V hV le_top hx
  have inv : (isAffineOpen_top Y).fromSpec = Spec.map (Scheme.ΓSpecIso (.of A)).inv :=
    (IsAffineOpen.fromSpec_top (X := Y)).trans (Scheme.isoSpec_Spec_inv (.of A))
  rw [PrimeSpectrum.comap_comp_apply, chart]
  change Spec.map (Scheme.ΓSpecIso (.of A)).inv ((isAffineOpen_top Y).primeIdealOf z) = f x
  rw [← inv]
  exact (isAffineOpen_top Y).fromSpec_primeIdealOf z

/-- Every element killed by a base specialization belongs to the chart prime at each
point over that specialization. The coordinate presentation uses its given base map. -/
public theorem fibreChartPrime_contains_kernel {A K : Type u} [CommRing A] [CommRing K]
    {B : Type v} [CommRing B] [Algebra A B] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of A)) (V : X.Opens) (hV : IsAffineOpen V)
    (e : B ≃+* Γ(X, V))
    (triangle : (f.appLE ⊤ V le_top).hom.comp
      (Scheme.ΓSpecIso (.of A)).symm.commRingCatIsoToRingEquiv.toRingHom =
      e.toRingHom.comp (algebraMap A B))
    (φ : A →+* K) (y : PrimeSpectrum K) (x : X) (hx : x ∈ V)
    (above : f x = Spec.map (CommRingCat.ofHom φ) y) :
    ∀ a ∈ RingHom.ker φ, algebraMap A B a ∈
      (hV.primeIdealOf ⟨x, hx⟩).asIdeal.comap e.toRingHom := by
  let P := hV.primeIdealOf ⟨x, hx⟩
  have contraction : PrimeSpectrum.comap (e.toRingHom.comp (algebraMap A B)) P = f x := by
    rw [← triangle]
    exact affineChartPrime_contraction f V hV x hx
  intro a ha
  change a ∈ (PrimeSpectrum.comap (e.toRingHom.comp (algebraMap A B)) P).asIdeal
  rw [contraction, above]
  change φ a ∈ y.asIdeal
  simpa only [RingHom.mem_ker.mp ha] using y.asIdeal.zero_mem

end FanoThreefolds.PanelE.GenusSeven.Existence
