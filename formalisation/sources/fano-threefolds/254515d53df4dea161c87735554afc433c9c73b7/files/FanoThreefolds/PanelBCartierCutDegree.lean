import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.ClosedImmersionTransport
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.DivisorIntersectionProper

open AlgebraicGeometry CategoryTheory

universe u

namespace FanoThreefolds.PanelB

/-- A Cartier cut preserves the degree of its polarization. The given closed immersion
can have an arbitrary source isomorphic over the base to the divisor. -/
theorem selfIntersection_cartier_cut {k : Type u} [Field k] {X Y : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (j : Y ⟶ X) [IsClosedImmersion j] [IsIntegral Y]
    (d : ℕ) (hX : topologicalKrullDim X ≤ (d+1 : ℕ)) (hY : topologicalKrullDim Y = d)
    (L : X.Modules) [AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (D : X.IdealSheafData) [Stacks.Divisors.IsEffectiveCartierDivisor D] (image : j.ker = D)
    (hD : topologicalKrullDim D.subscheme ≤ d) (divisor : L ≅ (Stacks.Divisors.invertibleSheaf D : X.Modules)) :
    haveI : IsProper (j ≫ s) := inferInstance
    selfIntersectionNumber k (j ≫ s) (𝟙 Y) d hY.le ((Scheme.Modules.pullback j).obj L) =
      selfIntersectionNumber k s (𝟙 X) (d+1) hX L := by
  have dim : topologicalKrullDim j.ker.subscheme ≤ d :=
    (congrArg (fun I : X.IdealSheafData => topologicalKrullDim I.subscheme) image).trans_le hD
  have restrict := intersectionNumber_subschemeι_ker_eq k s j d hY dim (fun _ => L)
  have same := intersectionNumber_congr_ideal k s image d dim hD (fun _ => L)
  have cut := intersectionNumber_eq_of_isEffectiveCartierDivisor k s (𝟙 X) d hX
    (fun _ => L) D hD (((Scheme.Modules.pullbackId X).app L) ≪≫ divisor)
  refine (restrict.trans same).trans ?_
  rw [selfIntersectionNumber_eq_intersectionNumber]
  simpa only [Category.comp_id] using cut.symm

end FanoThreefolds.PanelB
