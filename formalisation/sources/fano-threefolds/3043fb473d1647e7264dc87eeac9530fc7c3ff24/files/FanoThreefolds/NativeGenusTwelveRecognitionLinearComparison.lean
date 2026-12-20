import FanoThreefolds.NativeGenusTwelveRecognitionRelationRank
import FanoThreefolds.NativeGenusTwelveRecognitionOrderedSpan

/-! Lift the ordered entries to honest linear forms in the complete
anticanonical system. Their kernel is the exact sum of the two adjacent
swap systems and the contractions. -/

open AlgebraicGeometry Module
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
universe u v
namespace FanoThreefolds.PanelE.GenusTwelveRecognition.Ordered
open GenusTwelve (Column orderedDimension contraction)
open PanelB.LinearSection
open Readings
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type u} [Field k] {R : Type v} [CommRing R] [Algebra k R]

abbrev Coordinates (k : Type u) [Field k] := Fin (orderedDimension+1) → One k 13

theorem lift_entries [IsDomain R] (A : One k 13 →ₗ[k] R) (inj : Function.Injective A)
    (w : R) (nw : w ≠ 0) (x : Fin 3 → Fin 4 → R)
    (span : orderedSpan k w x = scaled (LinearMap.range A) w) :
    ∃ b : Coordinates k, Submodule.span k (Set.range b) = ⊤ ∧
      ∀ q : Column, w^2 * A (b (GenusTwelve.position q)) =
        Grassmannian.plucker (Net.graph w x) q := by
  let F := (LinearMap.mulLeft k (w^2)).comp A
  have faithful : Function.Injective F :=
    fun a b eq => inj (mul_left_cancel₀ (pow_ne_zero _ nw) eq)
  let e := Grassmannian.pluckerIndexEquiv 4 7
  let y (i : Fin (orderedDimension+1)) := Grassmannian.plucker (Net.graph w x) (e.symm i)
  have full : Submodule.span k (Set.range y) = LinearMap.range F := by
    have same : Set.range y =
        Set.range (fun q : Column => Grassmannian.plucker (Net.graph w x) q) := by
      change Set.range ((fun q : Column => Grassmannian.plucker (Net.graph w x) q) ∘ e.symm) = _
      rw [Set.range_comp,Equiv.range_eq_univ,Set.image_univ]
    rw [same]
    exact span.trans (LinearMap.range_comp _ _).symm
  have mem (i) : ∃ t, F t = y i := full.le (Submodule.subset_span (Set.mem_range_self i))
  choose b hb using mem
  refine ⟨b,Submodule.map_injective_of_injective faithful ?_,fun q => ?_⟩
  · have eq : F ∘ b = y := funext hb
    rw [Submodule.map_span,← Set.range_comp,eq,full,Submodule.map_top]
  · have r := hb (e q)
    unfold y at r
    rw [Equiv.symm_apply_apply] at r
    exact r

theorem compare (A : One k 13 →ₗ[k] R) (w : R) (x : Fin 3 → Fin 4 → R) (b : Coordinates k)
    (read : ∀ q : Column, w^2 * A (b (GenusTwelve.position q)) =
      Grassmannian.plucker (Net.graph w x) q)
    (F : Ambient k) :
    w^2 * A (linearPart b F) = evaluate k (Net.graph w x) F := by
  let T := (LinearMap.mulLeft k (w^2)).comp (A.comp (linearPart b))
  have eq : T = evaluate k (Net.graph w x) := by
    apply (variableBasis k orderedDimension).ext
    intro i
    obtain ⟨q,rfl⟩ := (Grassmannian.pluckerIndexEquiv 4 7).surjective i
    rw [variableBasis_apply]
    change w^2*A (linearPart b (variableForm k orderedDimension (GenusTwelve.position q))) =
      evaluate k (Net.graph w x) (orderedVariable k q)
    rw [linearPart_variable,evaluate_var]
    exact read q
  exact DFunLike.congr_fun eq F

theorem kernel [IsAlgClosed k] [IsDomain R] (A : One k 13 →ₗ[k] R)
    (inj : Function.Injective A) (B : GenusTwelve.Net k) (good : GenusTwelve.Admissible B)
    (w : R) (nw : w ≠ 0) (x : Fin 3 → Fin 4 → R) (b : Coordinates k)
    (hb : Submodule.span k (Set.range b) = ⊤)
    (read : ∀ q : Column, w^2 * A (b (GenusTwelve.position q)) =
      Grassmannian.plucker (Net.graph w x) q)
    (van : ∀ t c, GenusTwelve.contractedMinor ((B t).map (algebraMap k R))
      (Net.graph w x) c = 0) : linearRelations B = LinearMap.ker (linearPart b) := by
  letI : Module.Finite k (Ambient k) := Module.Finite.of_basis (variableBasis k orderedDimension)
  letI : Module.Finite k (One k 13) := Module.Finite.of_basis (variableBasis k 13)
  have rank : finrank k (LinearMap.ker (linearPart b)) = 196 := by
    have t : finrank k (One k 13) = 14 :=
      (finrank_eq_card_basis (variableBasis k 13)).trans (Fintype.card_fin _)
    have h := (linearPart b).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (linearPart_surjective b hb),finrank_top,t,ambient_rank] at h
    omega
  have inc : linearRelations B ≤ LinearMap.ker (evaluate k (Net.graph w x)) := by
    rw [relations_eq]
    refine sup_le (evaluate_swaps _) (Submodule.span_le.mpr ?_)
    rintro _ ⟨⟨t,c⟩,rfl⟩
    change equation B (t,c) ∈ LinearMap.ker (evaluate k (Net.graph w x))
    rw [LinearMap.mem_ker,equation,evaluate_contraction]
    exact van t c
  refine Submodule.eq_of_le_of_finrank_le ?_ (rank.le.trans (relations_lower B good))
  intro F hF
  rw [LinearMap.mem_ker]
  apply inj
  rw [map_zero]
  exact (mul_eq_zero.mp ((compare A w x b read F).trans (LinearMap.mem_ker.mp (inc hF)))).resolve_left
    (pow_ne_zero _ nw)

theorem frame_values [IsAlgClosed k] [CharZero k] [IsDomain R]
    (A : One k 13 →ₗ[k] R) (inj : Function.Injective A)
    (ρ : R →ₐ[k] k) (f : Frame ρ) (o : Orders (LinearMap.range A) ρ) :
    ∃ (B : GenusTwelve.Net k) (b : Coordinates k) (w : R) (x : Fin 3 → Fin 4 → R),
      LinearIndependent k B ∧ GenusTwelve.Admissible B ∧
      Submodule.span k (Set.range b) = ⊤ ∧ linearRelations B = LinearMap.ker (linearPart b) ∧
      w ≠ 0 ∧ ∀ q : Column, w^2 * A (b (GenusTwelve.position q)) =
        Grassmannian.plucker (Net.graph w x) q := by
  obtain ⟨B,w,x,ind,good,nw,h,van⟩ := f.reconstruct o
  obtain ⟨b,hb,read⟩ := lift_entries A inj w nw x h
  exact ⟨B,b,w,x,ind,good,hb,kernel A inj B good w nw x b hb read van,nw,read⟩

end FanoThreefolds.PanelE.GenusTwelveRecognition.Ordered
