import FanoThreefolds.NativeGenusTenConstructionSliceRows
import FanoThreefolds.NativeGenusTenConstructionSliceEtale
import Mathlib.RingTheory.MvPolynomial.Basic

open MvPolynomial
universe u
namespace FanoThreefolds.PanelE.GenusTen.Adjoint.Slice
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
variable (k : Type u) [Field k]

abbrev rowIdeal : Ideal (MvPolynomial Vars.{u} k) :=
  Ideal.span (Set.range (evaluateRow 0 ∘ rows k))

abbrev ChartAlgebra := relativeRing (rows k) 0

def chartCoefficient : k →+* ChartAlgebra k := (Ideal.Quotient.mk (rowIdeal k)).comp C

def chartTuple : Fin 5 → ChartAlgebra k := Ideal.Quotient.mk (rowIdeal k) ∘ liftedX k

theorem chart_conditions : conditions (graph (chartTuple k)) := by
  apply (evaluated_zero (Ideal.Quotient.mk (rowIdeal k))).mp
  intro b
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨b, rfl⟩)

/-- The first chart quotient maps to the successive monic extensions by
e = j = 0 and h = fit. -/
def toRoot : ChartAlgebra k →+* RootRing k := by
  let v := toParameters (universal k)
  let φ := eval₂Hom (coefficient k) (fun a : Vars.{u} => v a.down)
  have hit : φ ∘ liftedX k = v := funext fun a => eval₂Hom_X' _ _ (ULift.up a)
  have zero : ∀ b, φ (evaluateRow 0 (rows k b)) = 0 := by
    apply (evaluated_zero φ).mpr
    rw [hit]
    exact conditions_of_roots (universal k) (universal_roots k)
  have kills : rowIdeal k ≤ RingHom.ker φ := by
    apply Ideal.span_le.mpr
    rintro _ ⟨b, rfl⟩
    exact RingHom.mem_ker.mpr (zero b)
  exact Ideal.Quotient.lift (rowIdeal k) φ (fun _ ha => RingHom.mem_ker.mp (kills ha))

theorem toRoot_coefficient : (toRoot k).comp (chartCoefficient k) = coefficient k := by
  ext a
  simp [toRoot, chartCoefficient]

theorem toRoot_parameters : toRoot k ∘ chartTuple k = toParameters (universal k) := by
  funext a
  simp [toRoot, chartTuple, liftedX]

/-- The inverse sends t to the polynomial (fi)²h in the chart ring. -/
def fromRoot : RootRing k →+* ChartAlgebra k :=
  evaluation (chartCoefficient k) (toRoots (chartTuple k))
    (roots_of_conditions _ (chart_conditions k))

theorem fromRoot_coefficient : (fromRoot k).comp (coefficient k) = chartCoefficient k :=
  evaluation_coefficient (chartCoefficient k) (toRoots (chartTuple k))
    (roots_of_conditions _ (chart_conditions k))

theorem fromRoot_universal : fromRoot k ∘ universal k = toRoots (chartTuple k) :=
  evaluation_universal (chartCoefficient k) (toRoots (chartTuple k))
    (roots_of_conditions _ (chart_conditions k))

theorem to_from : (toRoot k).comp (fromRoot k) = RingHom.id (RootRing k) := by
  apply root_hom_ext
  · rw [RingHom.comp_assoc, fromRoot_coefficient, toRoot_coefficient, RingHom.id_comp]
  · change toRoot k ∘ (fromRoot k ∘ universal k) = universal k
    rw [fromRoot_universal, toRoots_map, toRoot_parameters, toRoots_toParameters _ (universal_roots k)]

theorem from_to : (fromRoot k).comp (toRoot k) = RingHom.id (ChartAlgebra k) := by
  have coeff : ((fromRoot k).comp (toRoot k)).comp (chartCoefficient k) = chartCoefficient k := by
    rw [RingHom.comp_assoc, toRoot_coefficient, fromRoot_coefficient]
  have vars : fromRoot k ∘ (toRoot k ∘ chartTuple k) = chartTuple k := by
    rw [toRoot_parameters, toParameters_map, fromRoot_universal,
      toParameters_toRoots _ (chart_conditions k)]
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro a
    exact DFunLike.congr_fun coeff a
  · rintro ⟨a⟩
    exact congrFun vars a

/-- The given five rows yield the three independent monic equations as an
isomorphism of algebras over the original field. -/
def chartEquiv : ChartAlgebra k ≃ₐ[k] RootRing k :=
  AlgEquiv.ofRingEquiv (f := RingEquiv.ofRingHom (toRoot k) (fromRoot k) (to_from k) (from_to k))
    (fun a => DFunLike.congr_fun (toRoot_coefficient k) a)

theorem chart_rank : Module.finrank k (relativeRing (rows k) 0) = 18 :=
  (chartEquiv k).toLinearEquiv.finrank_eq.trans (root_rank k)

theorem chart_etale [CharZero k] : Algebra.Etale k (relativeRing (rows k) 0) := by
  letI := root_etale k
  exact Algebra.Etale.of_equiv (chartEquiv k).symm

open AlgebraicGeometry CategoryTheory Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
open FanoThreefolds.PanelE.API20261208.GenusEight.Jets (coeffEquiv)

/-- The affine comparison is global on the literal projective test slice and
is compatible with the structure morphism over the original field. -/
theorem global_chart {Y : Scheme.{u}} (j : Y ⟶ Plane k) [IsClosedImmersion j]
    (ker : j.ker = cut (rows k)) :
    ∃ e : ChartAlgebra k ≃+* Γ(Y, ⊤),
      ((j ≫ projToSpecCoeff k 13).appLE ⊤ ⊤ le_top).hom.comp (coeffEquiv k).toRingHom =
        e.toRingHom.comp (algebraMap k (ChartAlgebra k)) := by
  let U := subschemeChart j 0
  have h : ∃ e : ChartAlgebra k ≃+* Γ(Y, U),
      ((j ≫ projToSpecCoeff k 13).appLE ⊤ U le_top).hom.comp (coeffEquiv k).toRingHom =
        e.toRingHom.comp (algebraMap k (ChartAlgebra k)) :=
    ⟨cutChart (rows k) j ker 0, cutChart_over (rows k) j ker 0⟩
  have hu : U = ⊤ := slice_chart_top j ker
  rwa [hu] at h

end
end FanoThreefolds.PanelE.GenusTen.Adjoint.Slice
