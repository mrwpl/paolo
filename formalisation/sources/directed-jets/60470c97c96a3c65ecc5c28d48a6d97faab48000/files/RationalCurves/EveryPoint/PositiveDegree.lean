import RationalCurves.EveryPoint.MotionFibre
import MiyaokaMori.Paper.S4Completion.FiberDegreeIdentity
import MiyaokaMori.Paper.S4Completion.NefPullbackAmple

/-! The positive degree argument uses a moving component above a
general closed point, the positive multiplicities of the fibre cycle,
nefness and numerical equivalence. -/

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
universe u
namespace RationalCurves.EveryPoint
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4400
set_option maxHeartbeats 1600000

variable {K : Type u} [Field K] [IsAlgClosed K] {B : SmoothProjectiveCurve K}
    {S : SmoothProjectiveSurface K} {X : SmoothProjectiveVariety K}
    (p : S.toScheme ⟶ B.toScheme) [hp : Surjective p] [p.IsOver (Spec (CommRingCat.of K))]
    (g : S.toScheme ⟶ X.toScheme) [g.IsOver (Spec (CommRingCat.of K))]

theorem fibre_positive (hD : FibreData p) (σ : B.carrier ⟶ S.toScheme)
    (hσ : σ ≫ p = 𝟙 B.carrier) (f : B.carrier ⟶ X.toScheme)
    (hf : f ≫ X.toScheme ↘ Spec (CommRingCat.of K) = B.carrier ↘ Spec (CommRingCat.of K))
    (he : σ ≫ g = f) (hn : g ≠ p ≫ f)
    (U : B.carrier.Opens) (hU : (U : Set B.carrier).Nonempty) :
    ∃ y₀ : B.carrier, y₀ ∈ U ∧ IsClosed ({y₀} : Set B.carrier) ∧
      0 < fiberDegree p hp (g ^* (X.OX 1)) y₀ := by
  haveI : IsProper (X.toScheme ↘ Spec (CommRingCat.of K)) :=
    IsProjectiveOver.isProper X.projective
  obtain ⟨a,ha,hy,hne⟩ := closed_motion p f g hf hn U hU
  obtain ⟨I,fi,e,D,hm,hdec,hcov,hconn,_⟩ := hD (p a) hy
  have hn' : g a ≠ g (σ (p a)) := by rw [← Scheme.Hom.comp_apply,he]; exact hne
  obtain ⟨i,hi⟩ := moving_component p g σ hσ a hn' D hcov hconn
  have hn₀ := (nef_pullback_ample g).1
  have hdeg : 0 < (g ^* (X.OX 1)) ⬝ (D i).fundamentalClass := by
    exact lt_of_le_of_ne (hn₀ (D i))
      (fun h => hi ((degree_eq_zero_iff_constant g (ample_OX_one X) (D i)).mp h.symm))
  refine ⟨p a,ha,hy,?_⟩
  rw [← special_fiber_degree p hp _ (p a) (p a) hy hy hdec]
  exact Finset.sum_pos' (fun j _ => mul_nonneg (Int.natCast_nonneg _) (hn₀ (D j)))
    ⟨i,Finset.mem_univ i,mul_pos (by exact_mod_cast hm i) hdeg⟩


end
end RationalCurves.EveryPoint
