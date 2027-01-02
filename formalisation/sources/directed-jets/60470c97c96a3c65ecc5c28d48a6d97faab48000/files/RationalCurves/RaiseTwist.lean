import RationalCurves.MixedPushforward

/-! Shift vanishing from a sheaf to the target of a map that is
invertible at the generic point. Both possible error sheaves are
controlled on lower supports. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves.Positivity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3600

open MiyaokaMori.CoherentDevissage

variable {X : Scheme.{u}} {F G : X.Modules} (A B : X.Modules)
  [A.IsLineBundle] [B.IsLineBundle]

theorem transfer (φ : F ⟶ G) (L : X.Modules) [L.IsLineBundle]
    (hk : Acyclic (Scheme.Modules.tensor (kernel φ) L))
    (hc : Acyclic (Scheme.Modules.tensor (cokernel φ) L))
    (h : Acyclic (Scheme.Modules.tensor F L)) :
    Acyclic (Scheme.Modules.tensor G L) := by
  have hi := (exact_twist L (coimageSequence_shortExact φ)).1 hk h
  have him := hi.iso (tensorCongrLeftIso (Abelian.coimageIsoImage φ) L)
  exact (exact_twist L (imageSequence_shortExact φ)).2 him hc

theorem eventual_transfer (φ : F ⟶ G) (hk : Mixed A B (kernel φ))
    (hc : Mixed A B (cokernel φ)) :
    ∃ N : ℕ, ∀ a b : ℕ, N ≤ a+b →
      Acyclic (Scheme.Modules.tensor F (blend A B a b)) →
      Acyclic (Scheme.Modules.tensor G (blend A B a b)) := by
  obtain ⟨N,hN⟩ := hk
  obtain ⟨M,hM⟩ := hc
  exact ⟨max N M,fun a b h => transfer φ _ (hN a b ((max_le_iff.mp h).1))
    (hM a b ((max_le_iff.mp h).2))⟩

variable [IsNoetherian X] [F.IsCoherent] [G.IsCoherent]

theorem off_point (x : X) (φ : F ⟶ G)
    (hφ : Function.Bijective ((stalkFunctor x).map φ).hom)
    (hv : ∀ y : X, x ∉ closure {y} →
      ∀ M : (X.pointClosure y).Modules, M.IsCoherent →
      Mixed ((Scheme.Modules.pullback (X.pointClosureι y)).obj A)
        ((Scheme.Modules.pullback (X.pointClosureι y)).obj B) M) :
    ∃ N : ℕ, ∀ a b : ℕ, N ≤ a+b →
      Acyclic (Scheme.Modules.tensor F (blend A B a b)) →
      Acyclic (Scheme.Modules.tensor G (blend A B a b)) := by
  have aux : ∀ M : X.Modules, M.IsCoherent → x ∉ M.support → Mixed A B M := by
    intro M hM hx
    apply mixed_support A B M.support M (by exact Set.Subset.rfl)
    intro y hy
    exact hv y (fun e => hx ((isClosed_support_of_isCoherent M).closure_subset_iff.mpr
      (Set.singleton_subset_iff.mpr hy) e))
  exact eventual_transfer A B φ
    (aux _ (isCoherent_kernel φ) (notMem_support_kernel_of_injective φ x hφ.1))
    (aux _ (isCoherent_cokernel φ) (notMem_support_cokernel_of_surjective φ x hφ.2))

end
end RationalCurves.Positivity
