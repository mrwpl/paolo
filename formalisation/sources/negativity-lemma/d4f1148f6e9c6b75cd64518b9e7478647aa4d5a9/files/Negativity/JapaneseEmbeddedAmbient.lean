import Negativity.JapaneseFiniteRingMapFraction

/-! A finite normal ambient polynomial ring is enough for finiteness of
normalization in any embedded intermediate function field. -/

noncomputable section

namespace Negativity

universe u v w z

/-- If the function field of a Noetherian base embeds in the fraction field
of a finite normal algebra over that base, its integral closure is finite.
This is the descent step needed after constructing a finite polynomial
overring containing a possibly inseparable function-field extension. -/
theorem finite_integralClosure_of_embedded_finite_normal_ringHom
    {R : Type u} {S : Type v} {K : Type w} {L : Type z}
    [CommRing R] [IsNoetherianRing R]
    [CommRing S] [IsDomain S] [IsIntegrallyClosed S]
    [Field K] [Field L] [Algebra R K]
    [Algebra S L] [IsFractionRing S L]
    (φ : R →+* S) (hφ : φ.Finite)
    (f : letI : Algebra R L := Algebra.compHom L φ
      K →ₐ[R] L) :
    Module.Finite R (integralClosure R K) := by
  letI : Algebra R L := Algebra.compHom L φ
  letI : Module.Finite R (integralClosure R L) :=
    finite_integralClosure_of_finite_ringHom_normal φ hφ
  exact finite_integralClosure_of_field_embedding f

end Negativity
