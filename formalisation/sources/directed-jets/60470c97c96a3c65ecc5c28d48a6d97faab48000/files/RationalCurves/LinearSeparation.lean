import RationalCurves.LinearCoefficientMap

/-! First-order separation by the ambient coefficients persists modulo
every ideal, including after pullback to the seed. -/

open MvPolynomial
universe u
namespace RationalCurves.Jets
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {D E R S : Type u} {I U : Type} [Fintype I] [CommRing D] [CommRing E] [CommRing R] [CommRing S]
  {k : ℕ}
variable [Fintype U] (α : D →+* R) (q : Fin k) (v : U → R)

def dotFirst (p : Parameters k U D) : R :=
  ∑ a, α (linearAt (q,a) p) * v a

theorem dotFirst_mul (p s : Parameters k U D) :
    dotFirst α q v (p*s) = α (constantCoeff p) * dotFirst α q v s +
      α (constantCoeff s) * dotFirst α q v p := by
  simp only [dotFirst, linearAt_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib,
    Finset.mul_sum, mul_assoc]

theorem separate {x : I → Trunc (Parameters k U D) (k+1)} (g : Generates x)
    (L : Ideal R) (h : ∀ b, dotFirst α q v (block x b) ∈ L) (a : U) : v a ∈ L := by
  classical
  have he (p : Parameters k U D) : dotFirst α q v p ∈ L := by
    refine g.induct p (fun z => dotFirst α q v z ∈ L) ?_ h ?_ ?_
    · intro c
      simp [dotFirst,linearAt_C]
    · intro p s hp hs
      have add : dotFirst α q v (p+s) = dotFirst α q v p + dotFirst α q v s := by
        simp only [dotFirst,map_add,add_mul,Finset.sum_add_distrib]
      rw [add]
      exact L.add_mem hp hs
    · intro p s hp hs
      rw [dotFirst_mul]
      exact L.add_mem (L.mul_mem_left _ hs) (L.mul_mem_left _ hp)
  simpa [dotFirst,linearAt_X] using he (X (q,a))

end
end RationalCurves.Jets
