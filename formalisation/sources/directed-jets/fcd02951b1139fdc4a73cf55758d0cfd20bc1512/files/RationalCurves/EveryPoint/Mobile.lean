import RationalCurves.EveryPoint.MarkedMap
import RationalCurves.EveryPoint.MovingPoint

/-! Coordinate statement of the generic image on the surface.
The coefficient map is the map of the ruling on function fields. -/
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

def PolynomialPoint [IsDominant p] (χ : Spec W.functionField ⟶ X) : Prop :=
  ∃ (θ : Polynomial B.functionField →+* W.functionField)
    (z₀ : Γ(X,A.target) →+* W.functionField),
    Function.Injective θ ∧ θ.comp Polynomial.C = (Scheme.dominantFunctionFieldMap p).hom ∧
    χ = point A.target_affine z₀ ∧
    ∀ j, θ (Q j) = θ (Q A.l) * z₀ (A.ratioOn j)

include e in
theorem moving_family [IsDominant p] (hp : p ≫ overField K B = overField K W)
    (hf : f ≫ overField K X = overField K B)
    (hQ : A.ExtendedSolution (constantsAt K B) (atGeneric f A.c.base h) b Q)
    (t : W.presheaf.stalk (s (genericPoint B))) (ht : t ≠ 0)
    (h₀ : s.stalkMap (genericPoint B) t = 0) :
    ∃ (φ : W.PartialMap X) (_ : φ.IsOver (Spec (CommRingCat.of K)))
      (hx : s (genericPoint B) ∈ φ.domain),
      Spec.map (s.stalkMap (genericPoint B)) ≫ φ.fromSpecStalkOfMem hx =
        genericTest B ≫ f ∧
      φ.fromFunctionField ≠ genericTest W ≫ p ≫ f ∧
      A.PolynomialPoint p Q φ.fromFunctionField := by
  obtain ⟨φ,hφ,hx,hm,δ,he,hf',j,hj⟩ :=
    A.marked_map s p e f h Q hp hf hQ t ht h₀
  refine ⟨φ,hφ,hx,hm,diagonal_distinct s p e f φ hx hm A.target_affine δ he _ hj,?_⟩
  let a := intoField W (s (genericPoint B))
  let k := markedCoefficients s p e
  refine ⟨a.comp (eval₂RingHom k t),a.comp δ,?_,?_,?_,?_⟩
  · exact (IsFractionRing.injective _ W.functionField).comp
      (coordinate_injective (s.stalkMap _).hom k t (marked_left s p e) h₀ ht)
  · rw [RingHom.comp_assoc,eval₂RingHom_comp_C]
    exact marked_into_field s p e
  · rw [← partial_generic φ hx,he,change_ring]
  · intro j
    dsimp only [RingHom.comp_apply,k]
    rw [hf' j,map_mul]

end Data.Chart
end
end RationalCurves.Cone
