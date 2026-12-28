import Mathlib.AlgebraicGeometry.Morphisms.Flat
import MiyaokaMori.AlgebraicGeometry.Modules.QuasiCoherent.MonoOfAppInjectiveAffineCover
import MiyaokaMori.AlgebraicGeometry.Modules.Pullback.PullbackSectionsBaseChangeTransport

/-! Flatness of the second projection preserves a quasi-coherent
subsheaf inclusion, even if the quotient is only locally free on U. -/

open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.Tangent
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

theorem flat_mono {Y X : Scheme.{u}} (f : Y ⟶ X) [Flat f]
    {V T : X.Modules} [V.IsQuasicoherent] [T.IsQuasicoherent] (i : V ⟶ T) [Mono i] :
    Mono ((Scheme.Modules.pullback f).map i) := by
  have cov : ∀ y : Y, ∃ A : X.Opens, ∃ B : Y.Opens, IsAffineOpen A ∧ IsAffineOpen B ∧
      y ∈ B ∧ B ≤ f ⁻¹ᵁ A := by
    intro y
    obtain ⟨A,hA,hy,_⟩ := exists_isAffineOpen_mem_and_subset (x := f y) (U := ⊤) (by simp)
    obtain ⟨B,hB,hz,hBA⟩ := exists_isAffineOpen_mem_and_subset (x := y) (U := f ⁻¹ᵁ A) hy
    exact ⟨A,B,hA,hB,hz,hBA⟩
  choose A B hA hB hmem hle using cov
  apply mono_of_app_injective_of_isAffineOpen _ B hB (fun y => ⟨y,hmem y⟩)
  intro y
  refine pullback_map_app_injective_of_flat f T (A y) (B y) (hle y) (hA y) (hB y) i
    (f.flat_appLE (hA y) (hB y) (hle y)) ?_
  have : Mono i.val :=
    @CategoryTheory.Functor.map_mono _ _ _ _ (SheafOfModules.forget _) inferInstance _ _ i ‹_›
  exact fun _ _ h => PresheafOfModules.injective_of_mono i.val (op (A y)) h

end RationalCurves.Tangent
