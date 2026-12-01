import Negativity.JapanesePureRationalEmbedding
import Negativity.JapanesePerfectCoefficientRoot

/-! A canonical rational-function ambient field for finite purely
inseparable extensions over an arbitrary positive-characteristic field. -/

noncomputable section

namespace Negativity

universe u v

/-- Every finite purely inseparable extension of `k(T)` embeds in
`k^perf(U)` over `k[T]`, where `T` maps to `U^(p^e)` and `e` is the exponent
of the extension. This is the infinite perfect-constant ambient field;
the remaining Japanese step is to descend its finitely many relevant
coefficients to a finite extension of `k`. -/
def pureRationalFunctionEmbeddingPerfectAmbient
    (k : Type u) (L : Type v)
    [Field k] [Field L]
    [Algebra (FractionRing (Polynomial k)) L]
    [FiniteDimensional (FractionRing (Polynomial k)) L]
    [IsPurelyInseparable (FractionRing (Polynomial k)) L]
    [Algebra (Polynomial k) L]
    [IsScalarTower (Polynomial k) (FractionRing (Polynomial k)) L]
    (p : ℕ) [Fact p.Prime] [CharP k p] :
    letI : Algebra (Polynomial k)
        (FractionRing (Polynomial (PerfectClosure k p))) :=
      Algebra.compHom (FractionRing (Polynomial (PerfectClosure k p)))
        ((Polynomial.compRingHom
          ((Polynomial.X : Polynomial (PerfectClosure k p)) ^
            (p ^ IsPurelyInseparable.exponent (FractionRing (Polynomial k)) L))).comp
          (Polynomial.mapRingHom (PerfectClosure.of k p)))
    L →ₐ[Polynomial k] FractionRing (Polynomial (PerfectClosure k p)) := by
  exact pureRationalFunctionEmbeddingOfCoefficientRoot
    k (PerfectClosure k p) L p
    (PerfectClosure.of k p)
    (perfectCoefficientRootMap k p
      (IsPurelyInseparable.exponent (FractionRing (Polynomial k)) L))
    (perfectCoefficientRootMap_pow k p
      (IsPurelyInseparable.exponent (FractionRing (Polynomial k)) L))

end Negativity
