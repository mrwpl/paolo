import RationalCurves.MixedTwist
import MiyaokaMori.AlgebraicGeometry.Cohomology.Pushforward.Stacks02uv

/-! Transfer uniform vanishing on a closed subscheme to its
pushforward, using the projection formula and the cohomology
of the closed embedding. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves.Positivity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3600

variable {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] (A B : X.Modules)
  (M : Z.Modules)

theorem Acyclic.push (h : Acyclic M) : Acyclic ((Scheme.Modules.pushforward i).obj M) := by
  intro p hp
  have := h p hp
  obtain ⟨e⟩ := sheafCohomology_closedImmersion_equiv i M p
  exact e.symm.injective.subsingleton

def pull_blend (a b : ℕ) :
    (Scheme.Modules.pullback i).obj (blend A B a b) ≅
      blend ((Scheme.Modules.pullback i).obj A) ((Scheme.Modules.pullback i).obj B) a b :=
  pullbackTensorIso i _ _ ≪≫ tensorCongrLeftIso (pullbackTensorPowIso i A a) _ ≪≫
    tensorCongrRightIso _ (pullbackTensorPowIso i B b)

theorem mixed_push (h : Mixed ((Scheme.Modules.pullback i).obj A)
    ((Scheme.Modules.pullback i).obj B) M) :
    Mixed A B ((Scheme.Modules.pushforward i).obj M) := by
  obtain ⟨N,hN⟩ := h
  refine ⟨N,fun a b hab => ?_⟩
  obtain ⟨e⟩ := nonempty_pushforward_tensor_pullback_iso_of_isClosedImmersion i M (blend A B a b)
  exact (Acyclic.push i _ ((hN a b hab).iso
    (tensorCongrRightIso M (pull_blend i A B a b).symm))).iso e

variable [IsNoetherian X] [A.IsLineBundle] [B.IsLineBundle]

theorem mixed_support (T : Set X) (F : X.Modules) [F.IsCoherent] (hF : F.support ⊆ T)
    (h : ∀ x ∈ T, ∀ G : (X.pointClosure x).Modules, G.IsCoherent →
      Mixed ((Scheme.Modules.pullback (X.pointClosureι x)).obj A)
        ((Scheme.Modules.pullback (X.pointClosureι x)).obj B) G) :
    Mixed A B F :=
  reduce_support T (Mixed A B) (fun _ _ => mixed_zero A B)
    (fun _ hS _ _ _ => mixed_exact A B hS)
    (fun x hx G hG _ e => (mixed_push _ A B G (h x hx G hG)).iso e) F hF

end
end RationalCurves.Positivity
