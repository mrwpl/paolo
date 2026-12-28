import RationalCurves.EtaleCoefficients

/-!
# The directed graph equation on an affine étale chart

Version 13, lines 236–261. D is the base, B is an étale neighbourhood
over the polynomial coordinates u,w, and s is the marked point over a
test D-algebra R. The entries of L belong to B itself. There is no
polynomiality or constancy restriction on L as a function of u,w.
-/

open Polynomial
namespace RationalCurves.Jets
noncomputable section

variable {I J D B R : Type*} [CommRing D] [CommRing B] [CommRing R] {k : ℕ}
  [Algebra (MvPolynomial (I ⊕ J) D) B] [Algebra.FormallyEtale (MvPolynomial (I ⊕ J) D) B]
  (φ : D →+* R) (s : B →+* R)
  (hs : ∀ p : MvPolynomial (I ⊕ J) D, s (algebraMap _ B p) = MvPolynomial.eval₂Hom φ 0 p)
  (u : Based (0 : I → R) k)

include hs in
theorem marked_lift (w : J → R[X]) :
    ∃! g : B →+* Trunc R (k+1),
      (∀ p : MvPolynomial (I ⊕ J) D,
        g (algebraMap _ B p) = reduce (k+1) (chartMap φ u w p)) ∧
      ∀ b, atZero k (g b) = s b :=
  etale_lift ((reduce (k+1)).comp (chartMap φ u w)) s
    fun p => (hs p).trans (chartMap_zero φ u w p).symm

variable [Fintype I] (L : J → I → B)

/-- Pointed jets in B together with the transverse coordinates satisfying
the graph condition. The last equality is in R[t]/(t^k). -/
def GraphLift (P : (J → R[X]) × (B →+* Trunc R (k+1))) : Prop :=
  (∀ j, (P.1 j).coeff 0 = 0) ∧ (∀ j, (P.1 j).natDegree ≤ k) ∧
  (∀ p : MvPolynomial (I ⊕ J) D, P.2 (algebraMap _ B p) =
    reduce (k+1) (MvPolynomial.eval₂Hom (C.comp φ) (Sum.elim u.poly P.1) p)) ∧
  (∀ b, atZero k (P.2 b) = s b) ∧
  ∀ j, reduce k (derivative (P.1 j)) =
    ∑ i, cut (Nat.le_succ k) (P.2 (L j i)) * reduce k (derivative (u.poly i))

include hs in
/-- Each free coordinate jet determines one and only one marked directed
jet in the chart. The alternative is exactly the absence of transverse
coordinates, or invertibility of the needed integers in the coefficient ring. -/
theorem etale_graph (h : IsEmpty J ∨ ∀ n < k, IsUnit (n+1 : R)) :
    ∃! P, GraphLift φ s u L P := by
  let g := fun w => (marked_lift φ s hs u w).exists.choose
  have hg (w : J → R[X]) := (marked_lift φ s hs u w).exists.choose_spec
  let l := fun (w : J → R[X]) (j : J) (i : I) => representative (g w (L j i))
  have comp : Compatible (graphRhs u.poly l) := by
    apply graph_compatible
    intro n w v he j i
    exact reg_compatible (chartMap φ u) (chartMap_compatible φ u) g
      (fun w => (hg w).1) (fun w v b => ((hg w).2 b).trans ((hg v).2 b).symm)
      n w v he (L j i)
  have sol : ∃! w, Solves (graphRhs u.poly l) k w := by
    rcases h with h | h
    · exact no_transverse _ _
    · exact solve_by_coefficients comp h
  have reduced (w : J → R[X]) (j : J) :
      reduce k (graphRhs u.poly l w j) =
        ∑ i, cut (Nat.le_succ k) (g w (L j i)) * reduce k (derivative (u.poly i)) := by
    rw [graphRhs, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, ← cut_reduce (Nat.le_succ k) (l w j i)]
    simp only [l, reduce_rep]
  have centred (w : J → R[X]) (h₀ : ∀ j, (w j).coeff 0 = 0) :
      chartMap φ u w = MvPolynomial.eval₂Hom (C.comp φ) (Sum.elim u.poly w) := by
    have e : (fun j => centre (w j)) = w := by funext j; simp [centre, h₀]
    rw [chartMap, e]
  obtain ⟨w, hw, uniq⟩ := sol
  refine ⟨(w,g w), ⟨hw.1,hw.2.1,?_,(hg w).2,?_⟩,?_⟩
  · intro p
    exact ((hg w).1 p).trans (by rw [centred w hw.1])
  · intro j
    exact (hw.2.2 j).trans (reduced w j)
  · rintro ⟨v,f⟩ ⟨h₀,hb,hf,hz,hd⟩
    have hfg : f = g v := by
      refine (marked_lift φ s hs u v).unique ⟨?_,hz⟩ (hg v)
      intro p
      rw [centred v h₀]
      exact hf p
    subst f
    have hv : v = w := uniq v ⟨h₀,hb,fun j => (hd j).trans (reduced v j).symm⟩
    subst v
    rfl

include hs in
theorem etale_graph_charZero {K : Type*} [Field K] [CharZero K] [Algebra K R] :
    ∃! P, GraphLift φ s u L P := by
  apply etale_graph φ s hs u L
  right
  intro n _
  have h : IsUnit ((n+1 : ℕ) : K) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
  simpa using h.map (algebraMap K R)

end
end RationalCurves.Jets
