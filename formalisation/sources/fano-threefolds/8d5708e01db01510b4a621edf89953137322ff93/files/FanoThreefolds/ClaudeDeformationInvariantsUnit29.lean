import StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionProper.GrothendieckExistenceProper

/-!
# Unit 29: Grothendieck existence, in the two forms used for Picard classes (light)

For `A` Noetherian and `I`-adically complete and `f : X ⟶ Spec A` proper, the completion functor
`Coh(𝒪_X) ⥤ Coh(X, I𝒪_X)` is an equivalence ([Stacks 088C],
`Stacks.Algebraization.isEquivalence_completionFunctor_of_isProper`). We record:

* `nonempty_iso_of_completion_iso_of_isProper`: coherent modules with isomorphic completions are
  isomorphic (full faithfulness) — used for E3 (ω^{-1} ≅ G^{⊗n} from agreement on all stages);
* `exists_completion_iso_of_isProper`: every coherent adic system is the completion of a coherent
  module (essential surjectivity) — used for E2 (algebraization of the formal line bundle).
-/

open AlgebraicGeometry CategoryTheory
universe u
namespace FanoThreefolds.PanelF.Claude20261208

open Stacks.Cohomology.FormalFunctions (baseIdealSheaf)

/-- **Coherent modules on a proper scheme over a complete Noetherian ring with isomorphic
completions are isomorphic.** -/
theorem nonempty_iso_of_completion_iso_of_isProper (A : Type u) [CommRing A] [IsNoetherianRing A]
    (I : Ideal A) [IsAdicComplete I A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) [IsProper f]
    [IsLocallyNoetherian X]
    (F G : AlgebraicGeometry.SheafOfModules.CoherentModules X.ringCatSheaf)
    (e : (Stacks.Algebraization.completionFunctor X (baseIdealSheaf A I f)).obj F ≅
      (Stacks.Algebraization.completionFunctor X (baseIdealSheaf A I f)).obj G) :
    Nonempty (F ≅ G) := by
  have := Stacks.Algebraization.isEquivalence_completionFunctor_of_isProper A I f
  exact ⟨(Stacks.Algebraization.completionFunctor X (baseIdealSheaf A I f)).preimageIso e⟩

/-- **Every coherent adic system on a proper scheme over a complete Noetherian ring is the
completion of a coherent module.** -/
theorem exists_completion_iso_of_isProper (A : Type u) [CommRing A] [IsNoetherianRing A]
    (I : Ideal A) [IsAdicComplete I A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) [IsProper f]
    [IsLocallyNoetherian X]
    (S : Stacks.Coherent.CoherentAdicSystems (baseIdealSheaf A I f)) :
    ∃ F : AlgebraicGeometry.SheafOfModules.CoherentModules X.ringCatSheaf,
      Nonempty ((Stacks.Algebraization.completionFunctor X (baseIdealSheaf A I f)).obj F ≅ S) := by
  have := Stacks.Algebraization.isEquivalence_completionFunctor_of_isProper A I f
  exact Functor.EssSurj.mem_essImage
    (F := Stacks.Algebraization.completionFunctor X (baseIdealSheaf A I f)) S

end FanoThreefolds.PanelF.Claude20261208
