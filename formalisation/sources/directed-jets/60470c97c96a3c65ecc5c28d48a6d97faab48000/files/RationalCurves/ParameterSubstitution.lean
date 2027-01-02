import RationalCurves.FreeChartAlgebra

/-! Ambient Taylor coefficients generate the free coordinate algebra
even after arbitrary scalar extension. -/

open MvPolynomial
universe u
namespace RationalCurves.Jets
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {D E R S : Type u} {I U : Type} [Fintype I] [CommRing D] [CommRing E] [CommRing R] [CommRing S]
  {k : ℕ}

def Generates (x : I → Trunc (Parameters k U D) (k+1)) : Prop :=
  Function.Surjective (tupleMap x)

variable {x : I → Trunc (Parameters k U D) (k+1)}

theorem Generates.induct (g : Generates x) (p : Parameters k U D)
    (P : Parameters k U D → Prop) (hc : ∀ d, P (C d)) (hb : ∀ a, P (block x a))
    (ha : ∀ p q, P p → P q → P (p+q)) (hm : ∀ p q, P p → P q → P (p*q)) : P p := by
  obtain ⟨z,rfl⟩ := g p
  induction z using MvPolynomial.induction_on with
  | C d => exact (show tupleMap x (C d) = C d from (tupleMap x).commutes d).symm ▸ hc d
  | add a b h₁ h₂ => rw [map_add]; exact ha _ _ h₁ h₂
  | mul_X p i h => rw [map_mul,tupleMap_X]; exact hm _ _ h (hb i)

theorem Generates.unique (g : Generates x) (α : D →+* R) [Algebra R S]
    {φ ψ : Parameters k U R →ₐ[R] S} (hb : ∀ a, φ (map α (block x a)) = ψ (map α (block x a))) :
    φ = ψ := by
  have h (p : Parameters k U D) : φ (map α p) = ψ (map α p) := by
    refine g.induct p (fun z => φ (map α z) = ψ (map α z)) (fun d => ?_) hb (fun a b ha hb => ?_) (fun a b ha hb => ?_)
    · rw [map_C]; exact (φ.commutes _).trans (ψ.commutes _).symm
    · rw [map_add,map_add,map_add,ha,hb]
    · rw [map_mul,map_mul,map_mul,ha,hb]
  apply MvPolynomial.algHom_ext
  intro i
  simpa only [map_X] using h (X i)

end
end RationalCurves.Jets
