import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.DivisionRing

/-! Version 13, relative coordinate choice. Pick an ordinary differential
basis on the fibre, then a subset restricting to a basis on the lifted
directions. Both choices use elements of the original spanning family. -/

open Module
universe u v w
namespace RationalCurves.EtaleChart
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {K : Type u} [Field K] {n r : ℕ} {J : Type v}

theorem pick (v : J → Fin n → K) (h : Submodule.span K (Set.range v) = ⊤) :
    ∃ t : Fin n ↪ J, ∃ b : Basis (Fin n) K (Fin n → K), ∀ i, b i = v (t i) := by
  classical
  obtain ⟨I, a, ha, hs, hi⟩ := exists_linearIndependent' K v
  let b := Basis.mk hi (hs.trans h).ge
  letI : Finite I := Module.Finite.finite_basis b
  letI := Fintype.ofFinite I
  let e : I ≃ Fin n := Fintype.equivOfCardEq
    ((finrank_eq_card_basis b).symm.trans (finrank_eq_card_basis (Pi.basisFun K (Fin n))))
  exact ⟨⟨a ∘ e.symm,ha.comp e.symm.injective⟩, b.reindex e, fun i => by
    rw [Basis.reindex_apply]; exact Basis.mk_apply _ _ _⟩

theorem select (v : J → Fin n → K) (h : Submodule.span K (Set.range v) = ⊤)
    (f : (Fin n → K) →ₗ[K] (Fin r → K)) (hf : Function.Surjective f) :
    ∃ t : Fin n ↪ J, ∃ a : Fin r ↪ Fin n,
      (Matrix.of (fun i => v (t i))).det ≠ 0 ∧
      (Matrix.of (fun i => f (v (t (a i))))).det ≠ 0 := by
  obtain ⟨t,b,hb⟩ := pick v h
  have hs : Submodule.span K (Set.range (f ∘ b)) = ⊤ := by
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top,
      LinearMap.range_eq_top.mpr hf]
  obtain ⟨a,c,hc⟩ := pick (f ∘ b) hs
  refine ⟨t,a,?_,?_⟩
  · have hu := (Pi.basisFun K (Fin n)).isUnit_det b
    rw [Pi.basisFun_det_apply] at hu
    simpa only [← hb,Function.comp_apply] using hu.ne_zero
  · have hu := (Pi.basisFun K (Fin r)).isUnit_det c
    rw [Pi.basisFun_det_apply] at hu
    have e : (fun i => f (v (t (a i)))) = ⇑c := funext fun i => by
      rw [hc,Function.comp_apply,hb]
    rw [e]
    exact hu.ne_zero

end
end RationalCurves.EtaleChart
