import RationalCurves.DirectedJetCharts

/-!
# Polynomial dependence of the graph solution

For polynomial chart data, solve once with indeterminate free coefficients.
Specialisation gives the unique solution over any algebra over the original
characteristic-zero field. This permits nonreduced coefficient rings.
-/

open Polynomial
namespace RationalCurves.Jets
noncomputable section

variable {I J K R S : Type*} [CommRing R] [CommRing S] {k : ℕ}

def changeBase (f : R →+* S) (u : I → R[X]) (i : I) := (u i).map f

theorem block_map (f : R →+* S) (u : Fin k → I → R) :
    changeBase f ((blockEquiv 0 k).symm u).poly =
      ((blockEquiv 0 k).symm (fun j i => f (u j i))).poly := by
  funext i
  ext n
  rw [changeBase, coeff_map]
  cases n with
  | zero => simp only [Based.centre, Pi.zero_apply, map_zero]
  | succ n =>
    by_cases hn : n < k
    · change f (blockEquiv 0 k ((blockEquiv 0 k).symm u) ⟨n,hn⟩ i) =
        blockEquiv 0 k ((blockEquiv 0 k).symm (fun j i => f (u j i))) ⟨n,hn⟩ i
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    · rw [coeff_eq_zero_of_natDegree_lt ((Based.bound _ i).trans_lt (by omega)),
        coeff_eq_zero_of_natDegree_lt ((Based.bound _ i).trans_lt (by omega)), map_zero]

variable [Fintype I]

theorem map_rhs (L : J → I → MvPolynomial (I ⊕ J) R)
    (u : I → R[X]) (w : J → R[X]) (f : R →+* S) :
    changeBase f (polyRhs L u w) =
      polyRhs (fun j i => (L j i).map f) (changeBase f u) (changeBase f w) := by
  funext j
  have h : (mapRingHom f).comp C = C.comp f := by ext; simp
  have he : (fun i => mapRingHom f (Sum.elim u w i)) =
      Sum.elim (changeBase f u) (changeBase f w) := by
    funext i
    cases i <;> rfl
  change mapRingHom f _ = _
  simp only [polyRhs, graphRhs, map_sum, map_mul, MvPolynomial.map_eval₂Hom, he, h,
    MvPolynomial.eval₂Hom_map_hom]
  simp only [changeBase, derivative_map, coe_mapRingHom]

theorem map_solution {L : J → I → MvPolynomial (I ⊕ J) R}
    {u : I → R[X]} {w : J → R[X]} (hw : Solves (polyRhs L u) k w) (f : R →+* S) :
    Solves (polyRhs (fun j i => (L j i).map f) (changeBase f u)) k (changeBase f w) := by
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_⟩
  · simp only [changeBase, coeff_map, hw.1, map_zero]
  · exact (natDegree_map_le).trans (hw.2.1 j)
  · rw [← map_rhs L u w f, agree_iff]
    intro n hn
    simp only [changeBase, derivative_map, coeff_map, agree_iff.mp (hw.2.2 j) n hn]

variable [Field K] [CharZero K]

def freeJet (k : ℕ) (I K : Type*) [Field K] :
    I → Polynomial (MvPolynomial (Fin k × I) K) :=
  ((blockEquiv 0 k).symm (fun q i => MvPolynomial.X (q,i))).poly

/-- Simultaneous polynomial formula in all r*k free coordinates. -/
theorem universal_solution (L : J → I → MvPolynomial (I ⊕ J) K) (k : ℕ) :
    ∃ W : J → Polynomial (MvPolynomial (Fin k × I) K),
      Solves (polyRhs (fun j i => (L j i).map MvPolynomial.C) (freeJet k I K)) k W ∧
      ∀ (f : K →+* S) (u : Fin k → I → S),
        Solves (polyRhs (fun j i => (L j i).map f) ((blockEquiv 0 k).symm u).poly) k
          (changeBase (MvPolynomial.eval₂Hom f (fun p => u p.1 p.2)) W) := by
  have hu : ∀ q < k, IsUnit ((q : MvPolynomial (Fin k × I) K)+1) := by
    intro q _
    have h : IsUnit ((q+1 : ℕ) : K) :=
      isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
    simpa using h.map (MvPolynomial.C : K →+* MvPolynomial (Fin k × I) K)
  obtain ⟨W,hW,_⟩ := solve_by_coefficients
    (poly_compatible (fun j i => (L j i).map MvPolynomial.C) (freeJet k I K)) hu
  refine ⟨W,hW,fun f u => ?_⟩
  have h := map_solution hW (MvPolynomial.eval₂Hom f (fun p => u p.1 p.2))
  have he : (MvPolynomial.eval₂Hom f (fun p : Fin k × I => u p.1 p.2)).comp
      (MvPolynomial.C : K →+* MvPolynomial (Fin k × I) K) = f := by ext; simp
  simpa only [freeJet, block_map, MvPolynomial.eval₂Hom_X', MvPolynomial.map_map, he] using h

end
end RationalCurves.Jets
