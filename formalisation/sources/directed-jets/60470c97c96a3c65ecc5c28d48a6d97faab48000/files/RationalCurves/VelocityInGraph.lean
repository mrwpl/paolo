import RationalCurves.ChartVelocity
import RationalCurves.EtaleChartUniversal

/-! Exact comparison with the recursive lifting problem. The transverse
polynomials are the unique representatives of the values of the actual
centred functions. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open RationalCurves.Jets Polynomial
universe u v
namespace RationalCurves.EtaleChart.Coordinates
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 740000

variable {X S : Scheme.{u}} {p : X ⟶ S} {s : S ⟶ X} {V : X.Modules}
  {n r k : ℕ} {i : V ⟶ dualSheaf (Omega p)} (c : Coordinates p s i n r)
  {R : Type v} [CommRing R] (α : Γ(S,c.base) →+* R)
  (t : Based (0 : Fin r → R) k) (P : Γ(X,c.domain) →+* Trunc R (k+1))

def FreeValues : Prop := ∀ j, P (c.u j) = reduce (k+1) (t.poly j)
def transverse (j : c.Transverse) := rep (P (c.w j))

def ChartGraph (v : c.Transverse → R[X]) : Prop :=
  letI := (c.coordinateMap c.order).toAlgebra
  GraphLift α (α.comp c.σ) t c.L (v,P)

theorem equation (v : c.Transverse → R[X]) :
    (∀ q, P (c.coordinateMap c.order q) = reduce (k+1)
      (MvPolynomial.eval₂Hom (C.comp α) (Sum.elim t.poly v) q)) ↔
    c.OverBase α P ∧ c.FreeValues t P ∧ ∀ j, P (c.w j) = reduce (k+1) (v j) := by
  constructor
  · intro h
    refine ⟨fun b => ?_,fun j => ?_,fun j => ?_⟩
    · simpa [coordinateMap] using h (MvPolynomial.C b)
    · simpa [coordinateMap,u] using h (MvPolynomial.X (.inl j))
    · simpa [coordinateMap,w] using h (MvPolynomial.X (.inr j))
  · rintro ⟨hb,hu,hw⟩
    have he : P.comp (c.coordinateMap c.order) =
        (reduce (k+1)).comp (MvPolynomial.eval₂Hom (C.comp α) (Sum.elim t.poly v)) := by
      apply MvPolynomial.ringHom_ext
      · intro b
        simpa [coordinateMap] using hb b
      · rintro (j|j)
        · simpa [coordinateMap,u] using hu j
        · simpa [coordinateMap,w] using hw j
    exact fun q => DFunLike.congr_fun he q

theorem from_graph {v : c.Transverse → R[X]} (h : c.ChartGraph α t P v) :
    c.DirectedArc α P ∧ c.FreeValues t P ∧ v = c.transverse P := by
  obtain ⟨_,hv,he,h₀,hd⟩ := h
  obtain ⟨hb,hu,hw⟩ := (c.equation α t P v).mp he
  refine ⟨(c.directed_iff α P).mpr ⟨⟨hb,h₀⟩,?_⟩,hu,?_⟩
  · intro j
    simp only [hw,show ∀ b, P (c.u b) = reduce (k+1) (t.poly b) from hu,speed_reduce]
    exact hd j
  · funext j
    exact eq_of_low_degree (hv j) (rep_bound _) ((hw j).symm.trans (rep_reduce _).symm)

theorem to_graph (e : s ≫ p = 𝟙 S) (h : c.DirectedArc α P) (g : c.FreeValues t P) :
    c.ChartGraph α t P (c.transverse P) := by
  obtain ⟨⟨hb,h₀⟩,hd⟩ := (c.directed_iff α P).mp h
  refine ⟨?_,fun j => rep_bound _,(c.equation α t P _).mpr
    ⟨hb,g,fun j => (rep_reduce _).symm⟩,h₀,?_⟩
  · intro j
    change (rep (P (c.w j))).coeff 0 = 0
    rw [← atZero_reduce (k := k),rep_reduce,h₀,w,c.at_section e,map_zero]
  · intro j
    have hh := hd j
    simp only [show ∀ b, P (c.u b) = reduce (k+1) (t.poly b) from g,speed_reduce] at hh
    exact hh

end
end RationalCurves.EtaleChart.Coordinates
