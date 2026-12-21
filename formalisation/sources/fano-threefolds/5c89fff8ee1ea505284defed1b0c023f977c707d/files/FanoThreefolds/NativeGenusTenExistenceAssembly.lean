import FanoThreefolds.NativeGenusTenExistenceCoefficients
import FanoThreefolds.NativeGenusTenExistenceRegularCharts
import FanoThreefolds.NativeGenusTenExistencePairMeet
import Mathlib.Algebra.MvPolynomial.Funext

open AlgebraicGeometry CategoryTheory MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)

universe u
namespace FanoThreefolds.PanelE.GenusTen.Existence
attribute [local instance] MvPolynomial.gradedAlgebra

/-- A single polynomial in the twenty-eight original coefficients controls
linear independence and the Jacobian on every mixed chart. -/
theorem regular_polynomial (k : Type u) [Field k] [CharZero k] :
    ∃ p : MvPolynomial Index k, p ≠ 0 ∧
      ∀ (K : Type u) [Field K] [Algebra k K] (a : Index → K), aeval a p ≠ 0 →
        LinearIndependent K (rows a) ∧ Adjoint.regularRows (rows a) := by
  classical
  choose q hq good using regular_chart k
  have hn : (∏ i, q i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hq i
  refine ⟨firstMinor k * ∏ i, q i, mul_ne_zero (firstMinor_ne_zero k) hn, ?_⟩
  intro K _ _ a ha
  rw [map_mul, map_prod, mul_ne_zero_iff] at ha
  exact ⟨rows_independent k a ha.1,
    fun i => good i K a (Finset.prod_ne_zero_iff.mp ha.2 i (Finset.mem_univ i))⟩

theorem rational_point (k : Type u) [Field k] [Infinite k] (p : MvPolynomial Index k)
    (hp : p ≠ 0) :
    ∃ a : Index → k, coefficientPoint k a (IsLocalRing.closedPoint k) ∈
      (PrimeSpectrum.basicOpen p : (Space k).Opens) := by
  have hit : ∃ a : Index → k, eval a p ≠ 0 := by
    by_contra! vanish
    exact hp (MvPolynomial.funext fun a => by simpa only [map_zero] using vanish a)
  obtain ⟨a,ha⟩ := hit
  exact ⟨a, (coefficientPoint_mem_basicOpen k a p).mpr ha⟩

/-- Apply the supplied-model theorem to the actual inclusion of the section.
The dimension formula uses nonemptiness of the projective intersection. -/
theorem fibre_of_regular (construct : GenusTenConstructionStatement.{u})
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (L : Fin 2 → Adjoint.Lin K)
    (ind : LinearIndependent K L) (reg : Adjoint.regularRows L) :
    FibreConclusion L := by
  let I := sectionIdeal L
  let s := I.subschemeι ≫ projToSpecCoeff K 13
  have ker : I.subschemeι.ker = I := Scheme.IdealSheafData.ker_subschemeι I
  letI ne : Nonempty I.subscheme := pair_nonempty K L
  letI sm : SmoothOfRelativeDimension 3 s :=
    Adjoint.smooth_of_regularRows L I.subschemeι ker reg
  have dim : topologicalKrullDim I.subscheme = 3 :=
    topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field 3 s
  exact ⟨ind, ne, dim, sm, construct K I.subscheme s I.subschemeι L ind rfl ker
    (SmoothOfRelativeDimension.smooth 3 s) dim⟩

theorem genusTenExistence_of_construction (construct : GenusTenConstructionStatement.{u}) :
    GenusTenExistenceStatement.{u} := by
  refine ⟨by simp [Index], ?_⟩
  intro k _ _ _
  obtain ⟨p,hp,good⟩ := regular_polynomial k
  refine ⟨PrimeSpectrum.basicOpen p, rational_point k p hp, ?_⟩
  intro K _ _ _ _ a inside
  obtain ⟨ind,reg⟩ := good K a ((coefficientPoint_mem_basicOpen k a p).mp inside)
  exact fibre_of_regular construct K (rows a) ind reg

end FanoThreefolds.PanelE.GenusTen.Existence
