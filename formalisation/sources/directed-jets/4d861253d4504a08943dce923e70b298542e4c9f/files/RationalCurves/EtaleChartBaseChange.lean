import RationalCurves.EtaleGraph
import RationalCurves.ChartCoefficients

/-! Truncated jets and the directed graph equation commute with changes
of coefficient rings, including passage to rings with nilpotents. -/

open Polynomial
namespace RationalCurves.Jets
noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {k n : ℕ}

def push (n : ℕ) : Trunc R n →+* Trunc S n :=
  Ideal.Quotient.lift _ ((reduce n).comp (mapRingHom f)) fun p hp => by
    apply reduce_zero_iff.mpr
    have h := Polynomial.map_dvd f (Ideal.mem_span_singleton.mp hp)
    rw [Polynomial.map_pow, Polynomial.map_X] at h
    exact h

theorem push_reduce (p : R[X]) :
    push f n (reduce n p) = reduce n (p.map f) := rfl

theorem push_cut (h : n ≤ k) (a : Trunc R k) :
    push f n (cut h a) = cut h (push f k a) := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
  change push f n (cut h (reduce k p)) = cut h (push f k (reduce k p))
  rw [cut_reduce, push_reduce, push_reduce, cut_reduce]

theorem zero_push (a : Trunc R (k+1)) :
    atZero k (push f (k+1) a) = f (atZero k a) := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
  change atZero k (push f (k+1) (reduce (k+1) p)) = f (atZero k (reduce (k+1) p))
  rw [push_reduce, atZero_reduce, atZero_reduce, coeff_map]

variable {I J D B : Type*} [CommRing D] [CommRing B]
  [Algebra (MvPolynomial (I ⊕ J) D) B]

def basedMap (u : Based (0 : I → R) k) : Based (0 : I → S) k where
  poly := changeBase f u.poly
  centre i := by rw [changeBase, coeff_map, u.centre, Pi.zero_apply, map_zero]; rfl
  bound i := natDegree_map_le.trans (u.bound i)

theorem coordinate_map (φ : D →+* R) (u : I → R[X]) (w : J → R[X])
    (p : MvPolynomial (I ⊕ J) D) :
    (MvPolynomial.eval₂Hom (C.comp φ) (Sum.elim u w) p).map f =
      MvPolynomial.eval₂Hom (C.comp (f.comp φ))
        (Sum.elim (changeBase f u) (changeBase f w)) p := by
  have hc : (mapRingHom f).comp (C.comp φ) = C.comp (f.comp φ) := by
    ext; simp
  have h : (fun x => mapRingHom f (Sum.elim u w x)) =
      Sum.elim (changeBase f u) (changeBase f w) := by
    funext x
    cases x <;> rfl
  change mapRingHom f _ = _
  rw [MvPolynomial.map_eval₂Hom, hc, h]

def mapLift (P : (J → R[X]) × (B →+* Trunc R (k+1))) :=
  (changeBase f P.1, (push f (k+1)).comp P.2)

theorem graph_base_change [Fintype I] {φ : D →+* R} {s : B →+* R}
    {u : Based (0 : I → R) k} {L : J → I → B}
    {P : (J → R[X]) × (B →+* Trunc R (k+1))} (h : GraphLift φ s u L P) :
    GraphLift (f.comp φ) (f.comp s) (basedMap f u) L (mapLift f P) := by
  obtain ⟨hz,hb,hc,hg,hd⟩ := h
  refine ⟨fun j => ?_, fun j => natDegree_map_le.trans (hb j), fun p => ?_,
    fun b => ?_, fun j => ?_⟩
  · simp only [mapLift, changeBase, coeff_map, hz, map_zero]
  · change push f _ (P.2 _) = _
    rw [hc, push_reduce, coordinate_map]
    rfl
  · change atZero k (push f _ (P.2 b)) = _
    rw [zero_push, hg]
    rfl
  · have eq := congrArg (push f k) (hd j)
    simp only [mapLift, changeBase, derivative_map, basedMap, RingHom.comp_apply,
      map_sum, map_mul, push_reduce, push_cut] at eq ⊢
    exact eq

end
end RationalCurves.Jets
