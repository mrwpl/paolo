import FanoThreefolds.NativeGenusSixConstructionDirectionForms
import FanoThreefolds.NativeGenusSixConstructionQuotientCoordinates

open MvPolynomial
open FanoThreefolds.PanelB.LinearSection

universe u

namespace FanoThreefolds.PanelE.GenusSix.Ordinary

variable {k : Type u} [Field k]

/-- The value of the vertex coordinate obtained by solving the selected row. -/
noncomputable def solvedForm (F : One k 10) : One k 9 :=
  (-(Direction.vertexCoefficient F)⁻¹) • Direction.directions F

/-- A graph in homogeneous coordinates. The ten Plücker coordinates are retained. -/
noncomputable def graphRows (g : One k 9) : Fin 11 → One k 9 :=
  Fin.cases g (variableForm k 9)

theorem graphRows_span (g : One k 9) : Submodule.span k (Set.range (graphRows g)) = ⊤ := by
  apply top_unique
  rw [← (variableBasis k 9).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  rw [variableBasis_apply]
  exact Submodule.subset_span (Set.mem_range.mpr ⟨i.succ, rfl⟩)

/-- Pullback by the graph is the identity on the entire direction polynomial ring. -/
theorem graph_substitution_directions (g : One k 9) (P : MvPolynomial (Fin 10) k) :
    substitution (graphRows g) (rename Fin.succ P) = P := by
  have morphisms : (substitution (graphRows g)).toRingHom.comp (rename (R := k) Fin.succ).toRingHom =
      RingHom.id (MvPolynomial (Fin 10) k) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change substitution (graphRows g) (rename Fin.succ (C a)) = C a
      rw [rename_C, substitution_C]
    · intro i
      change substitution (graphRows g) (rename Fin.succ (X i)) = X i
      rw [rename_X, substitution_X] <;> rfl
  exact RingHom.congr_fun morphisms P

theorem graph_kills_pivot (F : One k 10) (hc : Direction.vertexCoefficient F ≠ 0) :
    linearPart (graphRows (solvedForm F)) F = 0 := by
  apply Subtype.ext
  change substitution (graphRows (solvedForm F)) F.val = 0
  rw [Direction.decompose_linear F, map_add, map_mul, substitution_C, substitution_X,
    graph_substitution_directions]
  let c := Direction.vertexCoefficient F
  let t := (Direction.directions F).val
  change C c * ((-c⁻¹) • t) + t = 0
  have cancel : c * (-c⁻¹) = -1 := by rw [mul_neg, mul_inv_cancel₀ hc]
  rw [MvPolynomial.smul_eq_C_mul, ← mul_assoc, ← map_mul, cancel, map_neg, map_one, neg_one_mul,
    neg_add_cancel]

/-- The single pivot row generates the kernel on linear forms. -/
theorem graph_linear_kernel (F : One k 10) (hc : Direction.vertexCoefficient F ≠ 0) :
    LinearMap.ker (linearPart (graphRows (solvedForm F))) = Submodule.span k {F} := by
  let f := linearPart (graphRows (solvedForm F))
  letI : Module.Finite k (One k 10) := Module.Finite.of_basis (variableBasis k 10)
  letI : Module.Finite k (One k 9) := Module.Finite.of_basis (variableBasis k 9)
  have rank11 : Module.finrank k (One k 10) = 11 :=
    (Module.finrank_eq_card_basis (variableBasis k 10)).trans (Fintype.card_fin _)
  have rank10 : Module.finrank k (One k 9) = 10 :=
    (Module.finrank_eq_card_basis (variableBasis k 9)).trans (Fintype.card_fin _)
  have onto : Function.Surjective f := linearPart_surjective _ (graphRows_span _)
  have one : Module.finrank k (LinearMap.ker f) = 1 := by
    have sizes := f.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr onto, finrank_top, rank10, rank11] at sizes
    omega
  have nz : F ≠ 0 := by
    intro h
    apply hc
    simp [h, Direction.vertexCoefficient]
  have sub : Submodule.span k {F} ≤ LinearMap.ker f :=
    (Submodule.span_singleton_le_iff_mem F (LinearMap.ker f)).mpr
      (LinearMap.mem_ker.mpr (graph_kills_pivot F hc))
  exact (Submodule.eq_of_le_of_finrank_le sub (by rw [one, finrank_span_singleton nz])).symm

theorem graph_polynomial_kernel (F : One k 10) (hc : Direction.vertexCoefficient F ≠ 0) :
    RingHom.ker (substitution (graphRows (solvedForm F))).toRingHom = Ideal.span {F.val} := by
  let b := graphRows (solvedForm F)
  have rows : Submodule.span k (Set.range fun _ : Unit => F) = LinearMap.ker (linearPart b) := by
    rw [Set.range_const]
    exact (graph_linear_kernel F hc).symm
  simpa only [Set.range_const] using
    polynomial_kernel b (linearPart_surjective b (graphRows_span _)) (fun _ : Unit => F) rows

/-- The two remaining equations stay independent after eliminating X₀ on the pivot. -/
theorem residual_rows_independent (L : Fin 3 → One k 10) (ind : LinearIndependent k L)
    (p : Fin 3) (hc : Direction.vertexCoefficient (L p) ≠ 0) :
    LinearIndependent k (fun a : Fin 2 =>
      linearPart (graphRows (solvedForm (L p))) (L (p.succAbove a))) := by
  let f := linearPart (graphRows (solvedForm (L p)))
  have different : Disjoint (Set.range p.succAbove) ({p} : Set (Fin 3)) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨a, rfl⟩ member
    exact (Fin.succAbove_ne p a) (Set.mem_singleton_iff.mp member)
  have separated : Disjoint (Submodule.span k (Set.range (L ∘ p.succAbove))) (LinearMap.ker f) := by
    rw [graph_linear_kernel (L p) hc, Set.range_comp]
    simpa only [Set.image_singleton] using ind.disjoint_span_image different
  exact (ind.comp p.succAbove Fin.succAbove_right_injective).map (f := f) separated

end FanoThreefolds.PanelE.GenusSix.Ordinary
