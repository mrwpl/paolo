import FanoThreefolds.NativeGenusTwelveRecognitionInfinitesimal
import FanoThreefolds.NativeGenusTwelveRecognitionPluckerChart
import FanoThreefolds.APIGenusEightConstructionUnit20

/-! A nonzero nine by nine Jacobian minor on the recovered net.
The point is the initial plane in the very coordinates constructed
from the marked filtration. -/

open AlgebraicGeometry Module MvPolynomial
open FanoThreefolds.PanelE.API20261208.GenusEight.Jets (minor_iff)
universe u v
namespace FanoThreefolds.PanelE.GenusTwelveRecognition
open GenusTwelve (Column ChartVars equations contractedMinor)
open Ordered (initial)
noncomputable section

namespace Infinitesimal

variable {k : Type u} [Field k]

private theorem derivative {σ : Type u} [Fintype σ] (v : σ → k) (p : MvPolynomial σ k) :
    let a := aeval (fun i => (TrivSqZeroExt.inr (v i) : DualNumber k)) p
    a.fst = eval 0 p ∧ a.snd = ∑ i, eval 0 (pderiv i p) * v i := by
  classical
  dsimp only
  induction p using MvPolynomial.induction_on with
  | C a =>
      simp only [aeval_C,TrivSqZeroExt.algebraMap_eq_inl',Algebra.algebraMap_self_apply,
        TrivSqZeroExt.fst_inl,TrivSqZeroExt.snd_inl,eval_C,pderiv_C,map_zero,zero_mul,
        Finset.sum_const_zero,and_self]
  | add p q hp hq =>
      simp only [map_add,TrivSqZeroExt.fst_add,TrivSqZeroExt.snd_add,
        hp.1,hp.2,hq.1,hq.2,add_mul,Finset.sum_add_distrib,and_self]
  | mul_X p i hp =>
      rw [map_mul,aeval_X]
      constructor
      · simp
      · rw [TrivSqZeroExt.snd_mul,hp.1]
        rw [Finset.sum_eq_single i]
        · simp [pderiv_mul]
        · intro j _ ne
          rw [pderiv_mul,pderiv_X_of_ne ne.symm]
          simp
        · simp

private theorem minor {σ : Type u} [Fintype σ] (card : Fintype.card σ = 12)
    (P : Fin 9 → MvPolynomial σ k) (atZero : ∀ i, eval 0 (P i) = 0)
    (T : Submodule k (σ → k)) (low : finrank k T ≤ 3)
    (inc : ∀ v : σ → k, (∀ i, aeval
      (fun j => (TrivSqZeroExt.inr (v j) : DualNumber k)) (P i) = 0) → v ∈ T) :
    ∃ e : Fin 9 ↪ σ, (Matrix.of fun a b : Fin 9 => eval 0 (pderiv (e a) (P b))).det ≠ 0 := by
  classical
  let J : Matrix σ (Fin 9) k := Matrix.of fun j i => eval 0 (pderiv j (P i))
  have sub : LinearMap.ker J.transpose.mulVecLin ≤ T := by
    intro v hv
    apply inc v
    intro i
    have d := derivative v (P i)
    apply TrivSqZeroExt.ext
    · exact d.1.trans (atZero i)
    · exact d.2.trans (congrFun (LinearMap.mem_ker.mp hv) i)
  have bd := (Submodule.finrank_mono sub).trans low
  have n := J.transpose.mulVecLin.finrank_range_add_finrank_ker
  change J.transpose.rank + finrank k (LinearMap.ker J.transpose.mulVecLin) = _ at n
  rw [Matrix.rank_transpose,Module.finrank_fintype_fun_eq_card,card] at n
  have a := J.mulVecLin.finrank_range_add_finrank_ker
  change J.rank + finrank k (LinearMap.ker J.mulVecLin) = _ at a
  rw [Module.finrank_fin_fun] at a
  have hk : finrank k (LinearMap.ker J.mulVecLin) = 0 := by omega
  have ker := Submodule.finrank_eq_zero.mp hk
  apply (minor_iff J).mpr
  exact LinearMap.ker_eq_bot'.mp ker

private theorem transport {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (C : GenusTwelve.Form R) (M : GenusTwelve.Frame R) (c : Fin 7) :
    φ (contractedMinor C M c) = contractedMinor (C.map φ) (M.map φ) c := by
  unfold contractedMinor
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro q _
  by_cases h : q 0 < q 1 ∧ q 2 = c
  · rw [if_pos h,if_pos h,map_mul,Grassmannian.plucker_map]
    rfl
  · simp only [if_neg h,map_zero]

theorem chart_zero {S : Type v} [CommRing S] [Algebra k S]
    (B : GenusTwelve.Net k) (q : Column) (v : ChartVars.{u} q → S) :
    (∀ i, aeval v (equations B q i) = 0) ↔
      ∀ t c, contractedMinor ((B t).map (algebraMap k S))
        (Grassmannian.chartMatrix (k := 4) (n := 7) q v) c = 0 := by
  let φ : GenusTwelve.Polys k q →ₐ[k] S := aeval v
  have left : (∀ i, aeval v (equations B q i) = 0) ↔
      Ideal.span (Set.range (equations B q)) ≤ RingHom.ker φ := by
    rw [Ideal.span_le]
    constructor
    · rintro h _ ⟨i,rfl⟩
      exact h i
    · exact fun h i => h (Set.mem_range_self i)
  have entries : (GenusTwelve.universalFrame k q).map φ.toRingHom =
      Grassmannian.chartMatrix (k := 4) (n := 7) q v := by
    unfold GenusTwelve.universalFrame
    rw [← Grassmannian.chartMatrix_map (k := 4) (n := 7) q]
    exact congrArg (Grassmannian.chartMatrix (k := 4) (n := 7) q)
      (funext fun i => aeval_X (R := k) v i)
  have coeff (t : Fin 3) : ((B t).map C).map φ.toRingHom = (B t).map (algebraMap k S) := by
    ext i j
    exact aeval_C v (B t i j)
  have read (t : Fin 3) (c : Fin 7) :
      GenusTwelve.restrictRow q (GenusTwelve.familyRows B (t,c)) ∈ RingHom.ker φ ↔
      contractedMinor ((B t).map (algebraMap k S))
        (Grassmannian.chartMatrix (k := 4) (n := 7) q v) c = 0 := by
    change φ.toRingHom (GenusTwelve.restrictRow q (GenusTwelve.familyContraction (B t) c)) = 0 ↔ _
    rw [GenusTwelve.restrictRow_contraction,transport,entries,coeff]
  rw [left,GenusTwelve.equations_span,Ideal.span_le]
  constructor
  · exact fun h t c => (read t c).mp (h (Set.mem_range_self (t,c)))
  · rintro h _ ⟨⟨t,c⟩,rfl⟩
    exact (read t c).mpr (h t c)

private theorem outside (j : Fin 4) : Fin.natAdd 3 j ∉ Set.range initial := by
  rintro ⟨i,e⟩
  have h := congrArg Fin.val e
  change i.val = 3 + j.val at h
  omega

private def ix (i : Fin 3) (j : Fin 4) : ChartVars.{u} initial :=
  ULift.up (⟨Fin.natAdd 3 j,outside j⟩,i)

private def slots (k : Type u) [Field k] :
    (ChartVars.{u} initial → k) →ₗ[k] Mixed k where
  toFun v i j := v (ix i j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem slots_injective : Function.Injective (slots k) := by
  intro u v e
  have cover (j : Fin 7) (h : j ∉ Set.range initial) : ∃ d : Fin 4, j = Fin.natAdd 3 d := by
    revert h
    refine Fin.addCases (m := 3) (n := 4) (fun d h => ?_) (fun d _ => ⟨d,rfl⟩) j
    exact (h ⟨d,rfl⟩).elim
  funext a
  obtain ⟨⟨⟨j,h⟩,i⟩⟩ := a
  obtain ⟨d,rfl⟩ := cover j h
  exact congrFun (congrFun e i) d

private theorem chart_entries {S : Type v} [CommRing S] (v : ChartVars.{u} initial → S) :
    Grassmannian.chartMatrix (k := 4) (n := 7) initial v =
      Net.graph 1 (fun i j => v (ix i j)) := by
  ext i j
  refine Fin.addCases (m := 3) (n := 4) (fun b => ?_) (fun b => ?_) j
  · change Grassmannian.chartMatrix (k := 4) (n := 7) initial v i (initial b) = _
    rw [Grassmannian.chartMatrix_apply_self]
    simp only [Net.graph,Matrix.of_apply,Fin.append_left]
  · rw [Grassmannian.chartMatrix_apply_of_notMem (k := 4) (n := 7) initial _ _ (outside b)]
    simp only [Net.graph,Matrix.of_apply,Fin.append_right,ix]

private theorem marked_zero {R : Type v} [CommRing R] [Algebra k R]
    (ρ : R →ₐ[k] k) (B : GenusTwelve.Net k) (w : R) (x : Fin 3 → Fin 4 → R)
    (ew : ρ w = 1) (ex : ∀ i j, ρ (x i j) = 0)
    (van : ∀ t c, contractedMinor ((B t).map (algebraMap k R))
      (Net.graph w x) c = 0) :
    ∀ i, eval 0 (equations B initial i) = 0 := by
  have left : (Net.graph w x).map ρ.toRingHom =
      Grassmannian.chartMatrix (k := 4) (n := 7) initial (0 : ChartVars.{u} initial → k) := by
    rw [chart_entries]
    ext i j
    change ρ (Net.graph w x i j) = _
    refine Fin.addCases (m := 3) (n := 4) (fun b => ?_) (fun b => ?_) j <;>
      simp [Net.graph,ew,ex,apply_ite ρ]
  have right (t : Fin 3) : ((B t).map (algebraMap k R)).map ρ.toRingHom =
      (B t).map (algebraMap k k) := by
    ext i j
    exact ρ.commutes _
  have read := (chart_zero B initial (0 : ChartVars.{u} initial → k)).mpr (by
    intro t c
    rw [← left,← right t,← transport,van,map_zero])
  simpa only [aeval_eq_eval] using read

variable {R : Type v} [CommRing R] [Algebra k R] [IsDomain R]
    [CharZero k] [IsAlgClosed k]
    {V : Submodule k R} {ρ : R →ₐ[k] k} {f : Frame ρ}
    {L : Fin 3 → Fin 4 → PlaneRing k} {w : R} {x : Fin 3 → Fin 4 → R}
    {a : Fin 3 → Fin 6 → R} {z : Fin 4 → R}

/-- The nine defining equations already have full differential rank
at the marked plane, without any smoothness assumption on the net. -/
theorem marked_jacobian (h : Recovered f V L w x a z)
    (o : Orders V ρ) (lin : LinearMinors (f.leading V 3) L)
    (B : GenusTwelve.Net k) (good : GenusTwelve.Admissible B)
    (van : ∀ t c, contractedMinor ((B t).map (algebraMap k R))
      (Net.graph w x) c = 0) :
    (∀ i, eval 0 (equations B initial i) = 0) ∧
    ∃ e : Fin 9 ↪ ChartVars.{u} initial,
      (Matrix.of fun a b : Fin 9 => eval 0 (pderiv (e a) (equations B initial b))).det ≠ 0 := by
  classical
  have ew : ρ w = 1 := C_injective (Fin 3) k
    ((f.lead_zero w).symm.trans (h.ew.trans (map_one C).symm))
  have ex (i j) : ρ (x i j) = 0 := by
    have m : x i j ∈ RingHom.ker ρ ^ 1 := (h.tangent i j).2
    rw [pow_one] at m
    exact m
  have zero := marked_zero ρ B w x ew ex van
  refine ⟨zero,?_⟩
  letI : Fintype (ChartVars.{u} initial) := Fintype.ofFinite _
  have size : Fintype.card (ChartVars.{u} initial) = 12 :=
    (Nat.card_eq_fintype_card.symm).trans (GenusTwelve.chartVars_card initial)
  let G : (Forms k 1 →ₗ[k] k) →ₗ[k] Mixed k :=
    { toFun := fun ℓ i j => ℓ ⟨L i j,lin.linear i j⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let T := (LinearMap.range G).comap (slots k)
  have bd : finrank k T ≤ 3 := by
    have dim : finrank k (Forms k 1 →ₗ[k] k) = 3 := by
      rw [Module.finrank_linearMap_self,Forms,finrank_homogeneousSubmodule,Fintype.card_fin]
      decide
    have inc : T.map (slots k) ≤ LinearMap.range G := Submodule.map_comap_le _ _
    exact (Submodule.equivMapOfInjective (slots k) slots_injective T).finrank_eq.le.trans
      ((Submodule.finrank_mono inc).trans (G.finrank_range_le.trans dim.le))
  apply minor size _ zero T bd
  intro v sol
  have test := (chart_zero B initial (fun j => (TrivSqZeroExt.inr (v j) : DualNumber k))).mp sol
  rw [chart_entries] at test
  obtain ⟨ℓ,r⟩ := h.infinitesimal_graph o lin B good van (slots k v) test
  exact ⟨ℓ,funext fun i => funext (r i)⟩

end Infinitesimal
end
end FanoThreefolds.PanelE.GenusTwelveRecognition
