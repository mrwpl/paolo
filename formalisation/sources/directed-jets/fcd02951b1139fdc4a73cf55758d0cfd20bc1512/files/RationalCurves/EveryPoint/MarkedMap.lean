import RationalCurves.EveryPoint.StalkPoint
import RationalCurves.EveryPoint.FibreVariation

/-! Spreading out the morphism on the local ring at the generic
mark retains the specified value there and all generic coordinates. -/
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
universe u
namespace RationalCurves.Cone
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1950000
set_option maxRecDepth 4500

open AffinePoint EveryPoint
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] {d : Data i} {n r b : ℕ}

namespace Data.Chart
variable (A : d.Chart n r)

    {B W : Scheme.{u}} [IsIntegral B] [IsIntegral W]
    [B.Over (Spec (CommRingCat.of K))] [W.Over (Spec (CommRingCat.of K))]
    (s : B ⟶ W) (p : W ⟶ B) (e : s ≫ p = 𝟙 B)
    (f : B ⟶ X) (h : f (genericPoint B) ∈ A.c.base)
    (Q : Fin (d.N+1) → Polynomial B.functionField)

open Polynomial

include e in
theorem marked_map (hp : p ≫ overField K B = overField K W)
    (hf : f ≫ overField K X = overField K B)
    (hQ : A.ExtendedSolution (constantsAt K B) (atGeneric f A.c.base h) b Q)
    (t : W.presheaf.stalk (s (genericPoint B))) (ht : t ≠ 0)
    (h₀ : s.stalkMap (genericPoint B) t = 0) :
    ∃ (φ : W.PartialMap X) (_ : φ.IsOver (Spec (CommRingCat.of K)))
      (hx : s (genericPoint B) ∈ φ.domain),
      Spec.map (s.stalkMap (genericPoint B)) ≫ φ.fromSpecStalkOfMem hx =
        genericTest B ≫ f ∧
      ∃ δ : Γ(X,A.target) →+* W.presheaf.stalk (s (genericPoint B)),
        φ.fromSpecStalkOfMem hx = point A.target_affine δ ∧
        (∀ j, eval₂RingHom (markedCoefficients s p e) t (Q j) =
          eval₂RingHom (markedCoefficients s p e) t (Q A.l) * δ (A.ratioOn j)) ∧
        ∃ j, ∀ a : B.functionField, δ (A.ratioOn j) ≠ markedCoefficients s p e a := by
  let x := s (genericPoint B)
  let α := atGeneric f A.c.base h
  let k := markedCoefficients s p e
  rw [← atGeneric_field f hf A.c.base h] at hQ
  obtain ⟨δ,hδ,hs,hfrac,hj⟩ := A.local_family α Q hQ
    (s.stalkMap (genericPoint B)).hom k t (marked_left s p e) h₀ ht
  let χ := point A.target_affine δ
  have ha := point_generic f A.c.baseAffine h
  have hb : χ ≫ overField K X = W.fromSpecStalk x ≫ overField K W := by
    unfold χ
    rw [hδ,← change_ring,Category.assoc]
    rw [show point A.c.baseAffine α = _ from ha,Category.assoc,hf,
      ← Category.assoc,show Spec.map (CommRingCat.ofHom k) ≫ genericTest B = _
        from marked_base s p e,Category.assoc,hp]
  obtain ⟨U,hu,m,he,hm⟩ := spread_out_of_isGermInjective'
    (overField K W) (overField K X) χ hb
  let φ : W.PartialMap X := ⟨U,U.2.dense ⟨x,hu⟩,m⟩
  have hf' : φ.fromSpecStalkOfMem (x := x) hu = χ := he.symm
  refine ⟨φ,Scheme.PartialMap.isOver_iff.mpr hm,hu,?_,δ,hf',hfrac,hj⟩
  rw [hf']
  exact hs.trans ha

end Data.Chart
end
end RationalCurves.Cone
