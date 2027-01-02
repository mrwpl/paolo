import RationalCurves.EveryPoint.PositiveDegree
import MiyaokaMori.Paper.S4Completion.ChainArgument
import MiyaokaMori.Paper.S4Completion.NonconstantComponentExists

/-! Follow a chain starting at the given point on the section to
the first component with nonconstant image. -/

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

theorem first_component (hD : FibreData p) (σ : B.carrier ⟶ S.toScheme)
    (hσ : σ ≫ p = 𝟙 B.carrier) (f : B.carrier ⟶ X.toScheme)
    (hf : f ≫ X.toScheme ↘ Spec (CommRingCat.of K) = B.carrier ↘ Spec (CommRingCat.of K))
    (he : σ ≫ g = f) (hn : g ≠ p ≫ f)
    (y : B.carrier) (hy : IsClosed ({y} : Set B.carrier)) :
    ∃ D : IntegralCurve K S.toScheme, D.IsSmoothRational ∧
      (∀ t : D.carrier, p (D.ι t) = y) ∧
      ¬ IsConstantMorphism (D.ι ≫ g) ∧ f y ∈ Set.range (D.ι ≫ g) := by
  obtain ⟨y₀,_,hy₀,hpos⟩ := fibre_positive p g hD σ hσ f hf he hn ⊤ ⟨y,trivial⟩
  obtain ⟨I,fi,e,D,hm,hdec,hcov,hconn,hrat⟩ := hD y hy
  have hsum := special_fiber_degree p hp (g ^* (X.OX 1)) y y₀ hy hy₀ hdec
  obtain ⟨i,_,hi⟩ := exists_nonconstant_component g hm (nef_pullback_ample g).1 hpos hsum
  have hx : g.base (σ.base y) = f y :=
    congrArg (fun a : B.carrier ⟶ X.toScheme => a y) he
  obtain ⟨j,hj,q,⟨t,rfl⟩,heq⟩ :=
    chain_to_nonconstant g p hp σ hσ y (f y) hx hcov hconn ⟨i,hi⟩
  refine ⟨D j,hrat j,?_,hj,t,heq⟩
  intro z
  change (D j).ι.base z ∈ p.base ⁻¹' {y}
  rw [← hcov]
  exact Set.mem_iUnion.mpr ⟨j,z,rfl⟩


end
end RationalCurves.EveryPoint
