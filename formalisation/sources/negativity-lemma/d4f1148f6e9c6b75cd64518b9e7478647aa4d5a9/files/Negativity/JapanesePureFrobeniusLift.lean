import Mathlib.FieldTheory.PurelyInseparable.Exponent

/-! Embedding a finite purely inseparable extension by lifting the
iterated Frobenius through a compatible root map. -/

noncomputable section

namespace Negativity

universe u v w

/-- Let `L/F` be finite and purely inseparable. If a field `E` has two
embeddings `rootMap, baseMap : F → E` such that `rootMap(x^(p^e)) = baseMap(x)`
for the exponent `e` of `L/F`, then `L` embeds in `E` over `baseMap`.
The map is the composite of Mathlib's iterated Frobenius `L → F` with
`rootMap`. -/
def pureExtensionEmbeddingOfFrobeniusRoot
    (F : Type u) (L : Type v) (E : Type w)
    [Field F] [Field L] [Field E] [Algebra F L]
    [FiniteDimensional F L] [IsPurelyInseparable F L]
    (p : ℕ) [ExpChar F p]
    (rootMap baseMap : F →+* E)
    (hroot : ∀ x : F,
      rootMap (x ^ p ^ IsPurelyInseparable.exponent F L) = baseMap x) :
    letI : Algebra F E := baseMap.toAlgebra
    L →ₐ[F] E := by
  letI : Algebra F E := baseMap.toAlgebra
  let e := IsPurelyInseparable.exponent F L
  let fr : L →+* F :=
    IsPurelyInseparable.iterateFrobenius F L p (Nat.le_refl e)
  exact {
    toRingHom := rootMap.comp fr
    commutes' := by
      intro x
      change rootMap (fr (algebraMap F L x)) = baseMap x
      rw [IsPurelyInseparable.iterateFrobenius_algebraMap]
      exact hroot x
  }

end Negativity
