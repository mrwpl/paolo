import Negativity.JapanesePurePerfectAmbient
import Negativity.JapanesePerfectFiniteFactorization
import Negativity.JapaneseBasisFactorization
import Negativity.JapaneseBaseFieldRange
import Negativity.JapanesePowerBaseRange
import Negativity.JapaneseFieldRangeFactor
import Mathlib.LinearAlgebra.Dimension.Free

/-! Descent of a finite purely inseparable function-field extension from
perfect constants to a finite coefficient field. -/

noncomputable section

namespace Negativity

universe u v

/-- A finite purely inseparable extension of `k(T)` embeds, over `k[T]`,
in `k'(U)` for a finite purely inseparable coefficient extension `k'/k`
and `T ↦ U^(p^e)`. No perfection assumption on `k` is made. -/
theorem exists_finite_constants_pure_rational_embedding
    (k : Type u) (L : Type v)
    [Field k] [Field L]
    [Algebra (FractionRing (Polynomial k)) L]
    [FiniteDimensional (FractionRing (Polynomial k)) L]
    [IsPurelyInseparable (FractionRing (Polynomial k)) L]
    [Algebra (Polynomial k) L]
    [IsScalarTower (Polynomial k) (FractionRing (Polynomial k)) L]
    (p : ℕ) [Fact p.Prime] [CharP k p] :
    letI : Algebra k (PerfectClosure k p) := (PerfectClosure.of k p).toAlgebra
    ∃ k' : IntermediateField k (PerfectClosure k p),
      FiniteDimensional k k' ∧
      letI : Algebra (Polynomial k) (FractionRing (Polynomial k')) :=
        Algebra.compHom (FractionRing (Polynomial k'))
          ((Polynomial.compRingHom
            ((Polynomial.X : Polynomial k') ^
              (p ^ IsPurelyInseparable.exponent (FractionRing (Polynomial k)) L))).comp
            (Polynomial.mapRingHom (algebraMap k k')))
      Nonempty (L →ₐ[Polynomial k] FractionRing (Polynomial k')) := by
  let F := FractionRing (Polynomial k)
  let K := PerfectClosure k p
  let E := FractionRing (Polynomial K)
  let e := IsPurelyInseparable.exponent F L
  let q := p ^ e
  letI : Algebra k K := (PerfectClosure.of k p).toAlgebra
  let φK : Polynomial k →+* Polynomial K :=
    (Polynomial.compRingHom ((Polynomial.X : Polynomial K) ^ q)).comp
      (Polynomial.mapRingHom (algebraMap k K))
  letI : Algebra (Polynomial k) E := Algebra.compHom E φK
  let f : L →ₐ[Polynomial k] E := pureRationalFunctionEmbeddingPerfectAmbient k L p
  let b := Module.finBasis F L
  classical
  let s : Finset E := Finset.univ.image (fun i => f (b i))
  obtain ⟨k', hfin, hs⟩ :=
    exists_finite_constant_field_rational_factorization k p s
  let E' := FractionRing (Polynomial k')
  let g : E' →+* E := rationalFunctionCoefficientMap k' K (algebraMap k' K)
  let φ' : Polynomial k →+* Polynomial k' :=
    (Polynomial.compRingHom ((Polynomial.X : Polynomial k') ^ q)).comp
      (Polynomial.mapRingHom (algebraMap k k'))
  letI : Algebra (Polynomial k) E' := Algebra.compHom E' φ'
  have hbaseP : ∀ P : Polynomial k,
      algebraMap (Polynomial k) E P ∈ g.fieldRange := by
    exact polynomial_power_base_mem_coefficient_range k k' K q
  have hbaseF : ∀ a : F, f (algebraMap F L a) ∈ g.fieldRange :=
    fractionBase_image_mem_fieldRange (Polynomial k) F L E E' f g hbaseP
  have hbasis : ∀ i, f (b i) ∈ g.fieldRange := by
    intro i
    have hmem : f (b i) ∈ s := by simp [s]
    exact RingHom.mem_fieldRange.mpr
      (hs (f (b i)) hmem)
  have hall : ∀ x : L, f x ∈ g.fieldRange :=
    ringHom_fieldRange_contains_of_basis F L E E' f.toRingHom g b hbaseF hbasis
  let h : L →+* E' := factorFieldHomOfRange L E' E f.toRingHom g hall
  let hAlg : L →ₐ[Polynomial k] E' := {
    toRingHom := h
    commutes' := by
      intro P
      apply g.injective
      change g (factorFieldHomOfRange L E' E f.toRingHom g hall
        (algebraMap (Polynomial k) L P)) =
        g (algebraMap (Polynomial k) E' P)
      rw [factorFieldHomOfRange_comp]
      change f (algebraMap (Polynomial k) L P) =
        g (algebraMap (Polynomial k) E' P)
      rw [f.commutes]
      change algebraMap (Polynomial K) E (φK P) =
        g (algebraMap (Polynomial k') E' (φ' P))
      rw [rationalFunctionCoefficientMap_algebraMap]
      exact congrArg (algebraMap (Polynomial K) E)
        ((congrArg (fun ψ : Polynomial k →+* Polynomial K => ψ P)
          (polynomial_constants_power_tower k k' K q)).symm)
  }
  exact ⟨k', hfin, ⟨hAlg⟩⟩

end Negativity
