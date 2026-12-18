import FanoThreefolds.NativeGenusSevenExistenceChartKernel
import FanoThreefolds.NativeGenusSevenConstructionSmoothFlag
import FanoThreefolds.ClaudeGenusEightExistenceUnit10

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart
open FanoThreefolds.PanelE.API20261208.GenusEight.Jets (Full)
open FanoThreefolds.PanelE.Claude20261209.GenusEight.RChart
  (jacobian span_jacobian_eq_top exists_jacobian_notMem)
universe u
namespace FanoThreefolds.PanelE.GenusSeven.Existence
noncomputable section

variable (k : Type u) [Field k]
attribute [local instance] MvPolynomial.gradedAlgebra

theorem specialize_relativeRow (L : Fin 7 → Form k) (m : Fin 16) (i : Fin 7) :
    MvPolynomial.map (specialize k L) (relativeRow k m i) = Flag.evaluateRow m (L i) := by
  have hc : (specialize k L).comp (C : k →+* Coeff k) = RingHom.id k :=
    RingHom.ext fun a => by simp [specialize]
  change MvPolynomial.map (specialize k L) (PolynomialExtension.extend Index (Flag.graphAlgebra m)
    (dehomCoeff (Coeff k) m (universalForm k i).val)) = _
  rw [PolynomialExtension.map_extend_specialize (ι := Index) _ _ hc, dehom_map, map_universalForm]
  exact (Flag.evaluateRow_eq m (L i)).symm

private theorem full_specialized_rows (L : Fin 7 → Form k) (reg : Flag.regularRows L)
    (m : Fin 16) :
    Full (fun i => MvPolynomial.map (specialize k L) (relativeRow k m i)) := by
  have rows : (fun i => MvPolynomial.map (specialize k L) (relativeRow k m i)) =
      Flag.evaluateRow m ∘ L := funext (specialize_relativeRow k L m)
  have original : Full (Flag.evaluateRow m ∘ L) := reg m
  exact (congrArg (fun f : Fin 7 → MvPolynomial Flag.Vars.{u} k => Full f) rows).mpr original

/-- Every prime of the presented ring over the regular original-field tuple
avoids a seven-by-seven minor of the universal row derivatives. -/
theorem regularTuple_minor_avoids_prime [IsAlgClosed k] (L : Fin 7 → Form k)
    (reg : Flag.regularRows L) (m : Fin 16) (q : Ideal (relativeRing k m)) (prime : q.IsPrime)
    (overPoint : ∀ a ∈ RingHom.ker (specialize k L),
      algebraMap (Coeff k) (relativeRing k m) a ∈ q) :
    ∃ e : Fin 7 ↪ Flag.Vars.{u}, jacobian (relativeRow k m) e ∉ q := by
  let φ : Coeff k →+* k := specialize k L
  let r : Fin 7 → MvPolynomial Flag.Vars.{u} (Coeff k) := relativeRow k m
  have onto : Function.Surjective φ := fun a => ⟨C a, by simp [φ, specialize]⟩
  have full : Full (fun i => MvPolynomial.map φ (r i)) := full_specialized_rows k L reg m
  have unitIdeal : Ideal.span (Set.range (jacobian (fun i => MvPolynomial.map φ (r i)))) = ⊤ :=
    span_jacobian_eq_top (k := k) (σ := Flag.Vars.{u}) (m := 7) _ full
  exact @exists_jacobian_notMem (Coeff k) k Flag.Vars.{u} _ _ 7
    φ onto r q prime overPoint unitIdeal

end
end FanoThreefolds.PanelE.GenusSeven.Existence
