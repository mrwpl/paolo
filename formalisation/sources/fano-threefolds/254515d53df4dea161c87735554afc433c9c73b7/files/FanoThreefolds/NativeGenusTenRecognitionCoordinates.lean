import FanoThreefolds.NativeGenusTenRecognitionLinearSystem
import FanoThreefolds.NativeGenusTenRecognitionInput
import FanoThreefolds.NativeGenusTenRecognitionRank
import FanoThreefolds.NativeGenusTenConstructionChartEvaluation
import FanoThreefolds.NativeGenusBoundImageQuadrics

/-! Realize the fourteen values as linear forms in the complete system.
Their Pfaffians vanish on the full original scheme. -/

open AlgebraicGeometry CategoryTheory MvPolynomial TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u
namespace FanoThreefolds.PanelE.GenusTenRecognition
open PanelB.LinearSection (One embedding equation_comap restrictForm)
open PanelG.RegularCut (equationIdeal)
open GenusTen (adjointQuadrics adjointIdeal)
open LowGenus

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {Y : Scheme.{u}}

private theorem lift_spanning {A B : Type u} [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] (f : A →ₗ[k] B) (inj : Function.Injective f)
    (y : Fin 14 → B) (h : Submodule.span k (Set.range y) = LinearMap.range f) :
    ∃ b : Fin 14 → A, Submodule.span k (Set.range b) = ⊤ ∧ ∀ t, f (b t) = y t := by
  have mem (t : Fin 14) : ∃ a, f a = y t :=
    h.le (Submodule.subset_span (Set.mem_range_self t))
  choose b hb using mem
  refine ⟨b,Submodule.map_injective_of_injective inj ?_,hb⟩
  have eq : f ∘ b = y := funext hb
  rw [Submodule.map_span,← Set.range_comp,eq,h,Submodule.map_top]

private theorem inside_adjoint [IsIntegral Y] (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 11))
    {R : Type u} [CommRing R] [Algebra k R] (φ : MvPolynomial (Fin 12) k →ₐ[k] R)
    (prime : ∀ d (F : polyGrading k 11 d), φ F.val = 0 ↔
      F.val ∈ (i (genericPoint Y)).asHomogeneousIdeal)
    (b : Fin 14 → One k 11) (hb : Submodule.span k (Set.range b) = ⊤)
    (y : Fin 14 → R) (eq : ∀ t, φ (b t).val = y t)
    (van : ∀ q, GenusTen.Adjoint.values y q = 0) :
    adjointIdeal k ≤ (i ≫ embedding b hb).ker := by
  rw [adjointIdeal]
  apply iSup_le
  intro q
  rw [Scheme.Hom.ker_comp,Scheme.IdealSheafData.le_map_iff_comap_le]
  refine (equation_comap b hb (adjointQuadrics k q)).le.trans ?_
  apply GenusBound.Projection.equation_of_generic i 2
  apply (prime 2 _).mp
  change φ (aeval (fun t => (b t).val) (adjointQuadrics k q).val) = 0
  rw [comp_aeval_apply,funext eq]
  exact (GenusTen.Adjoint.eval_adjointQuadrics (algebraMap k R) y q).trans (van q)

/-- The original anticanonical embedding lifts to a spanning system on
the split adjoint variety, over the original coefficient field. -/
theorem adjoint_coordinates [IsAlgClosed k] [CharZero k] [IsIntegral Y]
    (s : Y ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (d : topologicalKrullDim Y = 3) (v : AtVolume s d 18)
    (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 11)) [IsClosedImmersion i]
    (ci : CompletePolarization s i) :
    ∃ (b : Fin 14 → One k 11) (hb : Submodule.span k (Set.range b) = ⊤),
      adjointIdeal k ≤ (i ≫ embedding b hb).ker := by
  obtain ⟨R,rc,dom,alg,φ,L,inj,val,prime,pr,jet⟩ := marked_input s d v i ci
  obtain ⟨y,span,van⟩ := reconstruct pr jet
  obtain ⟨b,hb,eq⟩ := lift_spanning L inj y span
  exact ⟨b,hb,inside_adjoint i φ prime b hb y
    (fun t => (val (b t)).symm.trans (eq t)) van⟩

end FanoThreefolds.PanelE.GenusTenRecognition
