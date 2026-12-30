import RationalCurves.WeightsOfEquations
import RationalCurves.ChartJetFamily

/-! Scaling the parameter preserves the graph equation, even with
variable coefficients L. Uniqueness forces every chart function to
have homogeneous Taylor coefficients in the universal free blocks. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open RationalCurves.Jets
universe u
namespace RationalCurves.EtaleChart.Coordinates
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {X S : Scheme.{u}} {p : X ⟶ S} {s : S ⟶ X} {V : X.Modules}
  {n r k : ℕ} {i : V ⟶ dualSheaf (Omega p)} (c : Coordinates p s i n r)
  {R : Type u} [CommRing R]

theorem scale_arc (α : Γ(S,c.base) →+* R) (P : Γ(X,c.domain) →+* Trunc R (k+1))
    (h : c.DirectedArc α P) (a : R) :
    c.DirectedArc α ((scaleT a _).comp P) := by
  obtain ⟨⟨hb,hc⟩,hv⟩ := (c.directed_iff α P).mp h
  refine (c.directed_iff _ _).mpr ⟨⟨fun d => ?_,fun x => ?_⟩,fun j => ?_⟩
  · rw [RingHom.comp_apply,hb,scale_const]
  · rw [RingHom.comp_apply,zero_scale,hc]
  · rw [RingHom.comp_apply,speed_scale,hv,map_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [lower,RingHom.comp_apply,scale_cut,speed_scale,map_mul]
    rw [mul_left_comm]

open MvPolynomial

def Universal (f : Γ(X,c.domain) →+* Trunc (Parameters k (Fin r) Γ(S,c.base)) (k+1)) : Prop :=
  c.DirectedArc C f ∧ c.FreeValues (parameters k (Fin r) Γ(S,c.base)) f ∧
  ∀ (B : Type u) [CommRing B] (α : Γ(S,c.base) →+* B)
    (b : Fin k → Fin r → B) (Q : Γ(X,c.domain) →+* Trunc B (k+1)),
    (c.DirectedArc α Q ∧ c.FreeValues ((blockEquiv 0 k).symm b) Q) ↔
      Q = (push (eval₂Hom α (fun j => b j.1 j.2)) (k+1)).comp f

variable {f : Γ(X,c.domain) →+* Trunc (Parameters k (Fin r) Γ(S,c.base)) (k+1)}

theorem free_raw (hf : c.Universal f) : f ∘ c.u = raw k (0 : Fin r → Γ(S,c.base)) := by
  funext j
  rw [Function.comp_apply,hf.2.1,raw,parameters,show (fun j : Fin r =>
      (C ((0 : Fin r → Γ(S,c.base)) j) : Parameters k (Fin r) Γ(S,c.base))) = 0
    from funext fun j => map_zero C]

theorem equivariant (e : s ≫ p = 𝟙 S) (hf : c.Universal f)
    (ψ : Parameters k (Fin r) Γ(S,c.base) →+* R) (a : R) :
    (scaleT a (k+1)).comp ((push ψ (k+1)).comp f) =
      (push (dilate wt ψ a) (k+1)).comp f := by
  let α := ψ.comp C
  let b := fun (q : Fin k) j => a^(q.val+1) * ψ (MvPolynomial.X (q,j))
  apply (hf.2.2 R α b _).mp
  refine ⟨c.scale_arc α _ (c.base_change _ e _ f hf.1 hf.2.1 ψ).1 a,?_⟩
  have hg := (c.base_change _ e _ f hf.1 hf.2.1 (dilate wt ψ a)).2
  rw [show basedMap (dilate wt ψ a) _ = _ from parameters_eval α b] at hg
  intro j
  rw [← hg j]
  have hr := dilate_tuple (0 : Fin r → Γ(S,c.base)) ψ a
  rw [← c.free_raw hf] at hr
  exact (congrFun hr j).symm

theorem coefficient_weight (e : s ≫ p = 𝟙 S) (hf : c.Universal f)
    (x : Γ(X,c.domain)) (j : Fin (k+1)) :
    IsWeightedHomogeneous wt (term (f x) j) j.val := by
  apply detect_weight
  have he := DFunLike.congr_fun (c.equivariant e hf Polynomial.C Polynomial.X) x
  simp only [RingHom.comp_apply] at he
  rw [← term_push,← he,term_scale,term_push]

end
end RationalCurves.EtaleChart.Coordinates
