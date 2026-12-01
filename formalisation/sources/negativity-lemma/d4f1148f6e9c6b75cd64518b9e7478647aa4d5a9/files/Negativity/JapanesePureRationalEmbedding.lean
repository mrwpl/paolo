import Negativity.JapaneseRationalRootMap

/-! A finite purely inseparable function-field extension embeds in a
rational function field once compatible coefficient roots are supplied. -/

noncomputable section

namespace Negativity

universe u v w

/-- Given a coefficient-root map for the exponent of a finite purely
inseparable extension of `k(T)`, the extension embeds over `k[T]` in
`k'(U)` under the substitution `T ↦ U^(p^e)`. -/
def pureRationalFunctionEmbeddingOfCoefficientRoot
    (k : Type u) (k' : Type v) (L : Type w)
    [Field k] [Field k'] [Field L]
    [Algebra (FractionRing (Polynomial k)) L]
    [FiniteDimensional (FractionRing (Polynomial k)) L]
    [IsPurelyInseparable (FractionRing (Polynomial k)) L]
    [Algebra (Polynomial k) L]
    [IsScalarTower (Polynomial k) (FractionRing (Polynomial k)) L]
    (p : ℕ) [ExpChar k p]
    (c d : k →+* k')
    (hd : ∀ a : k,
      d (a ^ p ^ IsPurelyInseparable.exponent (FractionRing (Polynomial k)) L) = c a) :
    letI : Algebra (Polynomial k) (FractionRing (Polynomial k')) :=
      Algebra.compHom (FractionRing (Polynomial k'))
        ((Polynomial.compRingHom
          ((Polynomial.X : Polynomial k') ^
            (p ^ IsPurelyInseparable.exponent (FractionRing (Polynomial k)) L))).comp
          (Polynomial.mapRingHom c))
    L →ₐ[Polynomial k] FractionRing (Polynomial k') := by
  let F := FractionRing (Polynomial k)
  let E := FractionRing (Polynomial k')
  let e := IsPurelyInseparable.exponent F L
  let φ : Polynomial k →+* Polynomial k' :=
    (Polynomial.compRingHom ((Polynomial.X : Polynomial k') ^ (p ^ e))).comp
      (Polynomial.mapRingHom c)
  letI : Algebra (Polynomial k) E := Algebra.compHom E φ
  letI : ExpChar F p :=
    expChar_of_injective_ringHom (algebraMap k F).injective p
  let root : F →+* E := rationalFunctionCoefficientMap k k' d
  let fr : L →+* F :=
    IsPurelyInseparable.iterateFrobenius F L p (Nat.le_refl e)
  refine { toRingHom := root.comp fr, commutes' := ?_ }
  intro P
  change root (fr (algebraMap (Polynomial k) L P)) =
    algebraMap (Polynomial k) E P
  rw [IsScalarTower.algebraMap_apply (Polynomial k) F L P]
  rw [IsPurelyInseparable.iterateFrobenius_algebraMap]
  exact rationalFunctionCoefficientMap_polynomial_frobenius k k' p e c d hd P

end Negativity
