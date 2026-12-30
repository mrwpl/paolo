import RationalCurves.RelativeJetIdeal

/-! Universality on test rings determines maps from a polynomial chart,
including their effect on the ambient coefficient algebra. -/

open MvPolynomial
universe u
namespace RationalCurves.Jets
noncomputable section
set_option maxHeartbeats 700000

variable {K D : Type u} {I U : Type} {A J : Type*} [Field K] [CommRing D] [Fintype I]
  {k e : ℕ} {F : Family K D I A J e}

def Family.IsChart (F : Family K D I A J e)
    (Q : I → Trunc (Parameters k U D) (k+1)) : Prop :=
  F.test C Q ∧
  ∀ (R : Type u) [CommRing R] (α : D →+* R) (x : I → Trunc R (k+1)), F.test α x ↔
    ∃! b : Fin k → U → R, (fun j => push (eval₂Hom α (fun i => b i.1 i.2)) (k+1) (Q j)) = x

variable {Q : I → Trunc (Parameters k U D) (k+1)} {R : Type u} [CommRing R]

theorem push_record (ψ : Parameters k U D →+* R) :
    ψ.comp (record C Q) = record (ψ.comp C) (push ψ (k+1) ∘ Q) := by
  apply MvPolynomial.ringHom_ext
  · intro d
    rw [RingHom.comp_apply,record_C,record_C,RingHom.comp_apply]
  · intro a
    rw [RingHom.comp_apply,record_X,record_X,block_push]

theorem record_origin (h : F.IsChart Q) (ψ : Parameters k U D →+* R) :
    push (ψ.comp (record C Q)) (k+1) ∘ raw k F.s = push ψ (k+1) ∘ Q := by
  rw [push_record]
  exact solution _ _ _ (F.test_push _ ψ Q h.1).1

theorem Family.IsChart.classifies (h : F.IsChart Q) (φ : Parameters k I D →+* R)
    (hφ : F.ideal k ≤ RingHom.ker φ) :
    ∃! ψ : Parameters k U D →+* R, ψ.comp (record C Q) = φ := by
  obtain ⟨b,hb,hb'⟩ := (h.2 R _ _).mp ((F.vanishing φ).mp hφ)
  let ψ := eval₂Hom (φ.comp C) (fun i : Fin k × U => b i.1 i.2)
  have hψ : ψ.comp C = φ.comp C := RingHom.ext fun _ => eval₂Hom_C _ _ _
  refine ⟨ψ,?_,?_⟩
  · change push ψ (k+1) ∘ Q = push φ (k+1) ∘ raw k F.s at hb
    rw [push_record,hψ,hb,record_raw]
  · intro g hg
    have hgc : g.comp C = φ.comp C := by
      rw [← hg]
      apply RingHom.ext
      intro d
      simp only [RingHom.comp_apply,record_C]
    have hx : eval₂Hom (φ.comp C) (fun i : Fin k × U => g (X i)) = g := by
      rw [← hgc]
      apply MvPolynomial.ringHom_ext
      · intro d
        exact eval₂Hom_C _ _ _
      · intro a
        exact eval₂Hom_X' _ _ _
    have he : (fun q u => g (X (q,u))) = b := by
      apply hb'
      simp only [hx]
      exact (record_origin h g).symm.trans (by rw [hg])
    apply MvPolynomial.ringHom_ext
    · intro d
      exact DFunLike.congr_fun (hgc.trans hψ.symm) d
    · intro a
      change g (X a) = eval₂Hom _ _ (X a)
      rw [eval₂Hom_X']
      exact congrFun (congrFun he a.1) a.2

end
end RationalCurves.Jets
