import Negativity.BirationalConnectedFibersStacks
import Negativity.SurfaceExceptionalConditionalEffectivity

/-!
The surface Negativity Lemma without an added connected-fiber premise. The
connectedness input is the pinned Stacks Stein-factorization theorem, applied
through the already proved isomorphism of the relative normalization with a
normal birational target. The approved all-dimensional target is unchanged.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem effective_of_projective_birational_normal_surface
    {k : Type u} [Field k]
    {Y X : Scheme.{u}}
    (sY : Y ⟶ Spec (.of k)) (sX : X ⟶ Spec (.of k))
    [IsNormalVariety sY] [IsNormalVariety sX]
    (hX : krullDim X = 2) (hY : krullDim Y = 2)
    (f : Y ⟶ X) [IsProjectiveMorphism f]
    (hf : IsBirationalMorphism f)
    (D : QWeilDivisor Y) (hD : IsQCartier D)
    (hnef : IsNefOver f (-D))
    (hpush : EffectiveCycle (pushforwardCycle f D)) :
    Effective D := by
  have hnormal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x) :=
    IsNormalVariety.integrallyClosed_stalk sX
  exact effective_of_preconnected_surface_fibers
    sY sX hX hY f hf
    (birational_preconnected_fibers hnormal f hf) D hD hnef hpush

end Negativity
