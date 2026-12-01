import Negativity.SurfaceExceptionalConditionalCrossing

/-! The surface Negativity Lemma follows from a connected-fiber premise.
This is a conditional intermediate theorem, not the approved final target:
connectedness of proper birational fibers over a normal base is still to be
proved in the pinned library. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem effective_of_preconnected_closed_surface_fibers
    {k : Type u} [Field k]
    {Y X : Scheme.{u}}
    (sY : Y ⟶ Spec (.of k)) (sX : X ⟶ Spec (.of k))
    [IsNormalVariety sY] [IsNormalVariety sX]
    (hX : krullDim X = 2) (hY : krullDim Y = 2)
    (f : Y ⟶ X) [IsProjectiveMorphism f]
    (hf : IsBirationalMorphism f)
    (hconn : ∀ x : X, IsClosed ({x} : Set X) → PreconnectedSpace (f.fiber x))
    (D : QWeilDivisor Y) (hD : IsQCartier D)
    (hnef : IsNefOver f (-D))
    (hpush : EffectiveCycle (pushforwardCycle f D)) :
    Effective D := by
  obtain ⟨n, hn, ⟨P⟩⟩ := hD
  have hD : IsQCartier D := ⟨n, hn, ⟨P⟩⟩
  exact effective_of_affine_principal_boundary_support_crossing
    sY sX f hf D hD hnef hpush n hn P
    (hasAffinePrincipalBoundarySupportCrossing_of_preconnected_closed_surface_fibers
      sY sX hX hY f hf D hpush n hn P hconn)

/-- The original conditional theorem, with its declaration preserved. -/
theorem effective_of_preconnected_surface_fibers
    {k : Type u} [Field k]
    {Y X : Scheme.{u}}
    (sY : Y ⟶ Spec (.of k)) (sX : X ⟶ Spec (.of k))
    [IsNormalVariety sY] [IsNormalVariety sX]
    (hX : krullDim X = 2) (hY : krullDim Y = 2)
    (f : Y ⟶ X) [IsProjectiveMorphism f]
    (hf : IsBirationalMorphism f)
    (hconn : ∀ x : X, PreconnectedSpace (f.fiber x))
    (D : QWeilDivisor Y) (hD : IsQCartier D)
    (hnef : IsNefOver f (-D))
    (hpush : EffectiveCycle (pushforwardCycle f D)) :
    Effective D :=
  effective_of_preconnected_closed_surface_fibers
    sY sX hX hY f hf (fun x _ => hconn x) D hD hnef hpush

end Negativity
