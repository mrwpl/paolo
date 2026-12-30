import RationalCurves.EveryPoint.ResolutionFamily
import RationalCurves.EveryPoint.FibreChain
import RationalCurves.EveryPoint.FirstImage

/-! Through the prescribed closed point take the first moving component
of the actual resolved fibre. No generality condition on that point. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Intersection
open scoped AlgebraicGeometry
universe u
namespace RationalCurves
open Cone
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4600

namespace EveryPoint
open Data.Chart
variable {K : Type u} [Field K] [IsAlgClosed K] {X : Scheme.{u}}
    [X.Over (Spec (CommRingCat.of K))] [IsIntegral X] [Smooth (overField K X)]
    [IsProper (overField K X)] {V : X.Modules}
    {i : V ⟶ Tangent.fields (overField K X)} [V.IsCoherent] [Mono i]
    {d : Data i} {n r b : ℕ} (A : d.Chart n r)
    (B : SmoothProjectiveCurve K) (f : B.carrier ⟶ X)
    (h : f (genericPoint B.carrier) ∈ A.c.base)
    (Q : Fin (d.N+1) → Polynomial B.carrier.functionField)

theorem every_fibre (hX : IsProjectiveOver K X) (hc : CharZero K ∨ IsIso i)
    (hf : f ≫ overField K X = overField K B.carrier)
    (hQ : A.ExtendedSolution (constantsAt K B.carrier) (atGeneric f A.c.base h) b Q)
    (x : X) (hm : x ∈ Set.range f) (hx : x ∈ Pfaffian.regular i) (hxc : IsClosed ({x} : Set X)) :
    DirectedThrough i x := by
  obtain ⟨S,β,hβ,U,hU,p,hp,hp',g,hg,σ,he,_,hσ,hσ',hn,hpt⟩ :=
    A.resolved_family B f h Q hX hf hQ
  have : IsProper (overField K B.carrier) := IsProjectiveOver.isProper B.projective
  have : JacobsonSpace B.carrier := LocallyOfFiniteType.jacobsonSpace (overField K B.carrier)
  obtain ⟨z,hz⟩ := hm
  obtain ⟨y,hy,hy'⟩ := nonempty_inter_closedPoints
    (show (f ⁻¹' ({x} : Set X)).Nonempty from ⟨z,hz⟩)
    (hxc.preimage f.continuous).isLocallyClosed
  have hyx : f y = x := hy
  have : IsOfFiniteType (overField K X) := {}
  let Y : SmoothProjectiveVariety K :=
    { carrier := X, smooth := (show Smooth (overField K X) from inferInstance),
      projective := hX, connected := inferInstance }
  have hfib := special_fibres (B := B) (S := S) p β hβ (U := U) hU he
  obtain ⟨D,hD,hpD,hmove,hm'⟩ :=
    first_component (B := B) (S := S) (X := Y) p g hfib σ hσ f hf hσ' hn y hy'
  refine directed_component (S := S) (B := B) A p g hp'.1 hg.1 hc Q hQ hpt D hD
    ?_ hmove x hx ?_
  · rw [hpD]
    exact hy'
  · exact hyx ▸ hm'

end EveryPoint
end
end RationalCurves
