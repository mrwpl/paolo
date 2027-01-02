import RationalCurves.AmpleFromVanishing
import RationalCurves.DensityOfSections
import MiyaokaMori.AlgebraicGeometry.Modules.LineBundle.UnitNonvanishingSection

/-! A section positive against an ample line makes A ample if A
is ample on all proper integral closed subschemes. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves.Positivity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3600


variable {K : Type u} [Field K] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K))
  [IsProper f] [IsIntegral X] (A H : X.Modules) [A.IsLineBundle] [H.IsLineBundle]

theorem generic_nonzero (s : Γ(A,⊤)) (hs : s ≠ 0) :
    genericPoint X ∈ A.nonvanishingLocus s := by
  apply mem_nonvanishingLocus_of_maximalIdeal_eq_bot _ _ _ (maximalIdeal_stalk_genericPoint_eq_bot X)
  intro h
  apply hs
  let x := genericPoint X
  obtain ⟨W,hw,j,_,e⟩ := A.presheaf.germ_eq x (show x ∈ ⊤ from trivial)
    (show x ∈ ⊤ from trivial) s 0 (h.trans (map_zero _).symm)
  exact DirectImage.line_injective A (leOfHom j) ⟨x,hw⟩ e

include f in
theorem ample_of_section (hH : IsAmple H)
    (hA : ∀ y : X, genericPoint X ∉ closure {y} →
      IsAmple ((Scheme.Modules.pullback (X.pointClosureι y)).obj A))
    (q : ℕ) (hq : 0 < q) (s : Γ(difference A H q,⊤)) (hs : s ≠ 0) : IsAmple A := by
  have := AlgebraicGeometry.Intersection.properFieldScheme_isNoetherian f
  apply ample_from_points A H hH
  intro y hc
  let I := (pointIdeal y).toModules
  have : I.IsCoherent := coherent_pointIdeal y
  have := coherent_twist (dual H) I
  obtain ⟨N,hN⟩ := diagonal_serre f A H hH hA q hq s (generic_nonzero _ s hs)
    (Scheme.Modules.tensor I (dual H))
  refine ⟨q*(N+1),Nat.mul_pos hq (Nat.succ_pos _),lift_point y hc _ ?_⟩
  exact (hN (N+1) (Nat.le_succ _)).iso (tensorAssocIso I (dual H) _)

end
end RationalCurves.Positivity
