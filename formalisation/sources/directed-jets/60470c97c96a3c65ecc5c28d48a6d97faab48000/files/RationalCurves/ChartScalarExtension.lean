import RationalCurves.GradedDescent
import RationalCurves.JetWeightQuotient

/-! Extension of scalars for the *actual* polynomial chart. The test
property over every coefficient algebra keeps the full relation ideal
after a change of base without any flatness hypothesis. -/

open MvPolynomial
universe u
namespace RationalCurves.Jets
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {K D E R S : Type u} {I U : Type} {A J : Type*} [Fintype I] [Field K] [CommRing D] [CommRing E] [CommRing R] [CommRing S]
  {k e : ℕ} {F : Family K D I A J e} {x : I → Trunc (Parameters k U D) (k+1)}

def Family.base (F : Family K D I A J e) (α : D →+* R) : Family K R I A J e :=
  ⟨α.comp F.κ,α ∘ F.s,F.G,F.ω⟩

def induced (x : I → Trunc (Parameters k U D) (k+1)) (α : D →+* R) :=
  push (map α) (k+1) ∘ x

theorem push_twice {n : ℕ} (α : D →+* R) (β : R →+* S) (a : Trunc D n) :
    push β n (push α n a) = push (β.comp α) n a := by
  apply term_ext
  intro j
  rw [term_push,term_push,term_push,RingHom.comp_apply]

theorem Family.IsChart.base (h : F.IsChart x) (α : D →+* R) :
    (F.base α).IsChart (induced x α) := by
  constructor
  · have e : (map α : Parameters k U D →+* Parameters k U R).comp C = C.comp α :=
      RingHom.ext fun _ => map_C _ _
    change F.test (C.comp α) _
    rw [← e]
    exact F.test_push C _ _ h.1
  · intro S _ β z
    change F.test (β.comp α) z ↔ _
    rw [h.2 S _ _]
    have e (v : Fin k × U → S) :
        (eval₂Hom β v).comp (map α) = eval₂Hom (β.comp α) v := by
      apply MvPolynomial.ringHom_ext
      · intro a
        rw [RingHom.comp_apply,map_C,eval₂Hom_C,eval₂Hom_C,RingHom.comp_apply]
      · intro a
        rw [RingHom.comp_apply,map_X,eval₂Hom_X',eval₂Hom_X']
    simp only [induced,Function.comp_apply,push_twice,e]

theorem induced_graded (h : Graded wt wt (tupleMap x).toRingHom) (α : D →+* R) :
    Graded wt wt (tupleMap (induced x α)).toRingHom := by
  constructor
  · intro a
    change IsWeightedHomogeneous wt (tupleMap _ (C a)) _
    rw [show tupleMap (induced x α) (C a) = C a from (tupleMap _).commutes _]
    exact isWeightedHomogeneous_C _ _
  · intro b
    change IsWeightedHomogeneous wt (tupleMap (induced x α) (X b)) _
    rw [tupleMap_X,induced,block_push]
    exact (map_graded α).image (chart_block_weight h b)

end
end RationalCurves.Jets
