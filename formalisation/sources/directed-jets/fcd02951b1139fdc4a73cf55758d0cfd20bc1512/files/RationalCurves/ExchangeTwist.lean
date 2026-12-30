import RationalCurves.MixedSerre

/-! A nonzero section of A^q ⊗ H⁻¹ exchanges one H for q copies
of A. Vanishing on lower supports makes the exchange uniform. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves.Positivity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3600

variable {X : Scheme.{u}} (A H F : X.Modules)

abbrev difference (q : ℕ) := Scheme.Modules.tensor (dual H) (tensorPow A q)

def cancel [H.IsLineBundle] (L : X.Modules) :
    Scheme.Modules.tensor H (Scheme.Modules.tensor (dual H) L) ≅ L :=
  (tensorAssocIso _ _ _).symm ≪≫
  tensorCongrLeftIso (Classical.choice (SheafOfModules.IsLineBundle.tensor_dual_iso H)) L ≪≫
  unitTensorLeftIso L

def removeH [H.IsLineBundle] (q : ℕ) :
    Scheme.Modules.tensor (Scheme.Modules.tensor F H) (difference A H q) ≅
      Scheme.Modules.tensor F (tensorPow A q) :=
  tensorAssocIso _ _ _ ≪≫ tensorCongrRightIso _ (cancel H _)

def rightStep (a b : ℕ) :
    Scheme.Modules.tensor (Scheme.Modules.tensor F H) (blend A H a b) ≅
    twist A H F a (b+1) :=
  tensorAssocIso _ _ _ ≪≫ tensorCongrRightIso F
    (commute _ _ ≪≫ tensorAssocIso _ _ _)

variable {K : Type u} [Field K] (f : X ⟶ Spec (CommRingCat.of K)) [IsProper f]
  [IsIntegral X] [A.IsLineBundle] [H.IsLineBundle] [F.IsCoherent]

include f in
theorem exchange (hH : IsAmple H)
    (hA : ∀ y : X, genericPoint X ∉ closure {y} →
      IsAmple ((Scheme.Modules.pullback (X.pointClosureι y)).obj A))
    (q : ℕ) (s : Γ(difference A H q,⊤))
    (hs : genericPoint X ∈ (difference A H q).nonvanishingLocus s) :
    ∃ N : ℕ, ∀ a b : ℕ, N ≤ a+b → Acyclic (twist A H F a (b+1)) →
      Acyclic (twist A H F (q+a) b) := by
  have := AlgebraicGeometry.Intersection.properFieldScheme_isNoetherian f
  let G := Scheme.Modules.tensor F H
  have : G.IsCoherent := coherent_twist H F
  have := coherent_twist (difference A H q) G
  have hv : ∀ y : X, genericPoint X ∉ closure {y} →
      ∀ M : (X.pointClosure y).Modules, M.IsCoherent →
      Mixed ((Scheme.Modules.pullback (X.pointClosureι y)).obj A)
        ((Scheme.Modules.pullback (X.pointClosureι y)).obj H) M :=
    fun y hy M _ => mixed_integral (X.pointClosureι y ≫ f) _ _ M (hA y hy)
      (IsAmple.pullback_of_isClosedImmersion _ H hH)
  obtain ⟨N,hN⟩ := off_point A H (genericPoint X) (multiply G s)
    (multiply_bijective G s _ hs) hv
  exact ⟨N, fun a b t ha => (hN a b t (ha.iso (rightStep A H F a b).symm)).iso
    (tensorCongrLeftIso (removeH A H F q) _ ≪≫ leftStep A H F q a b)⟩

end
end RationalCurves.Positivity
