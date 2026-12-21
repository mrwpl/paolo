import Mathlib.RingTheory.TensorProduct.Quotient
import StacksFrontier.RingTheory.KrullDimension.BaseChange

open scoped TensorProduct

namespace FanoThreefolds.PanelE
universe u v w

/-- Field extension preserves the dimension of a finite-type affine chart,
even when the two fields have different universes. This includes empty charts
and quotients with nilpotents. -/
theorem pointBase_chartDimension_fieldExtension
    (k : Type u) (K : Type v) (R : Type w)
    [Field k] [Field K] [CommRing R] [Algebra k K] [Algebra k R] [Algebra.FiniteType k R] :
    ringKrullDim (K ⊗[k] R) = ringKrullDim R := by
  letI := Algebra.TensorProduct.rightAlgebra (R := k) (A := K) (B := R)
  exact (Algebra.IsPushout.ringKrullDim_eq k K R (K ⊗[k] R)).symm

/-- Dimension of the actual closed subscheme on a chart after extending its
ideal. No assumption on radicality of the ideal is needed. -/
theorem pointBase_quotientChartDimension_fieldExtension
    (k : Type u) (K : Type v) (R : Type w)
    [Field k] [Field K] [CommRing R] [Algebra k K] [Algebra k R] [Algebra.FiniteType k R]
    (I : Ideal R) :
    ringKrullDim ((K ⊗[k] R) ⧸ I.map (Algebra.TensorProduct.includeRight (R := k) (A := K)).toRingHom) =
      ringKrullDim (R ⧸ I) := by
  let e := Algebra.TensorProduct.tensorQuotientEquiv (R := k) K R K I
  exact (ringKrullDim_eq_of_ringEquiv e.toRingEquiv).symm.trans
    (pointBase_chartDimension_fieldExtension k K (R ⧸ I))

end FanoThreefolds.PanelE
