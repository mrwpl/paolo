import FanoThreefolds.PanelBRecognitionAlgebra
import FanoThreefolds.PanelBPluckerChartIdeal

/-! Specialize the generic alternating matrix to the Artinian ternary
model. Exactness at its five quadratic generators lifts all specialized
relations and gives the intersection identity in the polynomial ring. -/

open MvPolynomial Matrix

universe u
namespace FanoThreefolds.PanelE.GenusSixRecognition.ConeVertex
open PanelB.Plucker PanelB.ArtinianModel

variable (k : Type u) [Field k]
local notation "S" => MvPolynomial (Fin 10) k
local notation "T" => MvPolynomial (Fin 3) k

noncomputable def pfIdeal : Ideal S :=
  Ideal.span (Set.range (signedFive (X : Fin 10 → S)))

theorem pfIdeal_eq :
    pfIdeal k = Ideal.span (Set.range fun i => (PanelB.pluckerQuadrics k i).val) := by
  rw [pfIdeal,signedFive_span]
  have forms : five (X : Fin 10 → S) = fun i => (PanelB.pluckerQuadrics k i).val := by
    funext i
    exact (aeval_quadric (X : Fin 10 → S) i).symm.trans (aeval_X_left_apply _)
  rw [forms]

noncomputable def ternaryMap : S →ₐ[k] T := aeval (ternaryEntries (X 0) (X 1) (X 2))

noncomputable def liftThree : T →ₐ[k] S := aeval ![X 8,X 1,X 2]

theorem specialize_lift (t : T) : ternaryMap k (liftThree k t) = t := by
  have inv : (ternaryMap k).comp (liftThree k) = AlgHom.id k T := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [ternaryMap,liftThree,ternaryEntries]
  exact DFunLike.congr_fun inv t

theorem specialize_surjective : Function.Surjective (ternaryMap k) :=
  fun t => ⟨liftThree k t,specialize_lift k t⟩

theorem specialize_signed (i : Fin 5) :
    ternaryMap k (signedFive (X : Fin 10 → S) i) =
      quadraticGenerators (X 0) (X 1) (X 2) i := by
  rw [← signedFive_ternary]
  fin_cases i <;> simp [signedFive,five,ternaryMap]

private theorem specialize_entries :
    (entries (X : Fin 10 → S)).map (ternaryMap k).toRingHom =
      entries (ternaryEntries (X 0 : T) (X 1) (X 2)) := by
  apply Matrix.ext
  intro i j
  change ternaryMap k (entries (X : Fin 10 → S) i j) =
    entries (ternaryEntries (X 0 : T) (X 1) (X 2)) i j
  fin_cases i <;> fin_cases j <;> simp [entries,ternaryMap]

private theorem pfaffian_relation {A : Type*} [CommRing A] (p : Fin 10 → A) (v : Fin 5 → A) :
    ∑ i, ((entries p).mulVec v) i * signedFive p i = 0 := by
  have skew : (entries p)ᵀ = -entries p := by
    apply Matrix.ext
    intro i j
    change entries p j i = -(entries p i j)
    fin_cases i <;> fin_cases j <;> simp [entries]
  have eq := Matrix.dotProduct_transpose_mulVec (entries p) (signedFive p) v
  rw [skew,Matrix.neg_mulVec,dotProduct_neg,entries_mulVec_signedFive,dotProduct_zero,
    neg_eq_zero] at eq
  exact (dotProduct_comm ((entries p).mulVec v) (signedFive p)).trans eq

set_option maxHeartbeats 550000 in
private theorem lift_relation (w : Fin 5 → S)
    (zero : ternaryMap k (∑ i, w i * signedFive (X : Fin 10 → S) i) = 0) :
    ∃ b : Fin 5 → S, (∀ i, ternaryMap k (w i - b i) = 0) ∧
      ∑ i, b i * signedFive (X : Fin 10 → S) i = 0 := by
  let a := ternaryMap k ∘ w
  let Q := quadraticGenerators (X 0 : T) (X 1) (X 2)
  have rel : Fintype.linearCombination T Q a = 0 := by
    simpa only [map_sum,map_mul,specialize_signed,Fintype.linearCombination_apply,
      smul_eq_mul,Q,a,Function.comp_apply] using zero
  obtain ⟨v,hv⟩ := ((exact_ternary_complex (k := k)).2.2.1 a).mp rel
  let t := liftThree k ∘ v
  let M := entries (X : Fin 10 → S)
  refine ⟨M.mulVec t,fun i => ?_,pfaffian_relation X t⟩
  have tv : (ternaryMap k).toRingHom ∘ t = v := funext fun j => specialize_lift k (v j)
  rw [map_sub,sub_eq_zero]
  change a i = (ternaryMap k).toRingHom (M.mulVec t i)
  unfold M
  rw [RingHom.map_mulVec,specialize_entries,tv]
  exact (congrFun hv i).symm

/-- After subtracting a lifted column combination from the coefficients,
each coefficient lies in the parameter ideal. -/
theorem specialization_intersection :
    pfIdeal k ⊓ RingHom.ker (ternaryMap k).toRingHom =
      RingHom.ker (ternaryMap k).toRingHom * pfIdeal k := by
  refine le_antisymm ?_ (le_inf Ideal.mul_le_right Ideal.mul_le_left)
  intro x hx
  obtain ⟨w,hw⟩ := (Submodule.mem_span_range_iff_exists_fun S).mp
    (show x ∈ Submodule.span S (Set.range (signedFive (X : Fin 10 → S))) from hx.1)
  simp only [smul_eq_mul] at hw
  have z : ternaryMap k x = 0 := RingHom.mem_ker.mp hx.2
  obtain ⟨b,hb,eq⟩ := lift_relation k w (by rw [hw,z])
  have e : ∑ i, (w i - b i) * signedFive (X : Fin 10 → S) i = x := by
    simp only [sub_mul,Finset.sum_sub_distrib,hw,eq,sub_zero]
  rw [← e]
  refine Submodule.sum_mem _ fun i _ => ?_
  have hi : signedFive (X : Fin 10 → S) i ∈ pfIdeal k := Ideal.mem_span_range_self
  exact Ideal.mul_mem_mul (RingHom.mem_ker.mpr (hb i)) hi

end FanoThreefolds.PanelE.GenusSixRecognition.ConeVertex
