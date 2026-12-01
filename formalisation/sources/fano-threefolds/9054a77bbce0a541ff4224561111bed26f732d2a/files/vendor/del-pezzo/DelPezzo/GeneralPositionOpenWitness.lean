import DelPezzo.GeneralPositionOpenFormWitness
import DelPezzo.GeneralPositionOpenChartPoints
import DelPezzo.GeneralPositionOpenChartOrder
import DelPezzo.GeneralPositionOpenIndices
import DelPezzo.GeneralPositionOpenProduct

open AlgebraicGeometry MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open Stacks.ProjectiveChart (dehomCoeff)

universe u

namespace DelPezzo.PlaneConfiguration

noncomputable section

variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]

private def enumerateSubset {n : ℕ} (I : Finset (Fin 8)) (h : I.card = n) : Fin n ↪ Fin 8 where
  toFun i := ((Finset.equivFinOfCardEq h).symm i).val
  inj' := fun _ _ he => (Finset.equivFinOfCardEq h).symm.injective (Subtype.ext he)

private theorem enumerateSubset_mem {n : ℕ} (I : Finset (Fin 8)) (h : I.card = n) (i : Fin n) :
    enumerateSubset I h i ∈ I := ((Finset.equivFinOfCardEq h).symm i).property

private theorem exists_good_eight :
    ∃ q : Fin 8 → Point k, Function.Injective (fun i => value k (q i)) ∧
      PlaneGeneralPosition k (markedSet k q) := by
  classical
  choose q hq ha using (fun i : Fin 8 =>
    exists_point_with_chartCoords k (0 : Fin 3) (Explicit.affineWitness k i))
  have congrCoords (p p' : Point k) (hp : value k p ∈ pivotOpen k 0)
      (hp' : value k p' ∈ pivotOpen k 0) (h : p = p') :
      chartCoords k p 0 hp = chartCoords k p' 0 hp' := by
    subst p'
    rfl
  have inj : Function.Injective (fun i => value k (q i)) := by
    intro i j hij
    have h := congrCoords (q i) (q j) (hq i) (hq j) (value_injective k hij)
    have hc : Explicit.affineWitness k i = Explicit.affineWitness k j :=
      (ha i).symm.trans (h.trans (ha j))
    exact (Explicit.parameter k).injective (congrFun hc 0)
  have ev {d : ℕ} (F : polyGrading k 2 d) (i : Fin 8)
      (h : value k (q i) ∈ (planeEquationIdeal k F).support) :
      eval (Explicit.affineWitness k i) (dehomCoeff k (0 : Fin 3) F.val) = 0 := by
    rw [← ha i]
    exact (mem_planeEquation_support_iff_eval k (q i) 0 (hq i)
      (chartPrime_asIdeal k (q i) 0 (hq i)) F).1 h
  refine ⟨q, inj, (generalPosition_iff_indexed k q inj).2 ⟨?_, ?_, ?_⟩⟩
  · intro I hI F hv
    apply Subtype.ext
    apply Explicit.lineForm_eq_zero k (enumerateSubset I hI) F
    intro i
    exact ev F _ (hv _ (enumerateSubset_mem I hI i))
  · intro I hI F hv
    apply Subtype.ext
    apply Explicit.conicForm_eq_zero k (enumerateSubset I hI) F
    intro i
    exact ev F _ (hv _ (enumerateSubset_mem I hI i))
  · intro _ j F hv hd
    apply Subtype.ext
    apply Explicit.cubicForm_eq_zero k j F (fun i => ev F i (hv i))
    have h := (planeEquation_stalk_le_sq_iff_evalJet k (q j) 0 (hq j)
      (chartPrime_asIdeal k (q j) 0 (hq j)) F).1 hd
    rw [← ha j]
    exact h.2

/-- For every r ≤ 8 there is an ordered tuple of distinct actual k-valued
points of the polynomial projective plane satisfying the original equation
and stalk general-position tests. The empty tuple is included. -/
theorem exists_good_tuple (r : ℕ) (hr : r ≤ 8) :
    ∃ q : Fin r → Point k, Function.Injective (fun i => value k (q i)) ∧
      PlaneGeneralPosition k (markedSet k q) := by
  obtain ⟨q, inj, hq⟩ := exists_good_eight k
  let e := Fin.castLEEmb hr
  let t : Fin r → Point k := fun i => q (e i)
  refine ⟨t, inj.comp e.injective, generalPosition_of_subset k ?_ ?_ hq⟩
  · intro x hx
    obtain ⟨i, hi⟩ := (mem_markedSet k t x).1 hx
    exact (mem_markedSet k q x).2 ⟨e i, hi⟩
  · exact (card_markedSet k q inj).le

end
end DelPezzo.PlaneConfiguration
