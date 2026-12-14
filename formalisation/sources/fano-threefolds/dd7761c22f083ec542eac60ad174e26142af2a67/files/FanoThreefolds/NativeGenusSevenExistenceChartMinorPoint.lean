module

public import FanoThreefolds.NativeGenusSevenExistenceFibrePrime

open AlgebraicGeometry CategoryTheory

universe u v w
namespace FanoThreefolds.PanelE.GenusSeven.Existence

/-- Prime avoidance in the presented chart ring gives an actual basic open
containing the chosen scheme point above the specified coefficient point. -/
public theorem exists_chart_basicOpen_of_avoiding_primes
    {A K : Type u} [CommRing A] [CommRing K] {B : Type v} [CommRing B] [Algebra A B]
    {X : Scheme.{u}} {ι : Type w}
    (f : X ⟶ Spec (CommRingCat.of A)) (V : X.Opens) (hV : IsAffineOpen V)
    (e : B ≃+* Γ(X, V))
    (triangle : (f.appLE ⊤ V le_top).hom.comp
      (Scheme.ΓSpecIso (.of A)).symm.commRingCatIsoToRingEquiv.toRingHom =
        e.toRingHom.comp (algebraMap A B))
    (φ : A →+* K) (y : PrimeSpectrum K) (d : ι → B)
    (avoid : ∀ q : Ideal B, q.IsPrime →
      (∀ a ∈ RingHom.ker φ, algebraMap A B a ∈ q) → ∃ i, d i ∉ q)
    (x : X) (hx : x ∈ V) (above : f x = Spec.map (CommRingCat.ofHom φ) y) :
    ∃ i, x ∈ X.basicOpen (e (d i)) := by
  let z : V := ⟨x, hx⟩
  let P : PrimeSpectrum Γ(X, V) := hV.primeIdealOf z
  let q : Ideal B := P.asIdeal.comap e.toRingHom
  have prime : q.IsPrime := Ideal.comap_isPrime e.toRingHom P.asIdeal
  have contraction : ∀ a ∈ RingHom.ker φ, algebraMap A B a ∈ q :=
    fibreChartPrime_contains_kernel (A := A) (K := K) (B := B) (X := X)
      f V hV e triangle φ y x hx above
  obtain ⟨i, outside⟩ := avoid q prime contraction
  have outsidePoint : e (d i) ∉ P.asIdeal := outside
  exact ⟨i, (mem_chart_basicOpen_iff (X := X) (V := V) hV z (e (d i))).mpr outsidePoint⟩

end FanoThreefolds.PanelE.GenusSeven.Existence
