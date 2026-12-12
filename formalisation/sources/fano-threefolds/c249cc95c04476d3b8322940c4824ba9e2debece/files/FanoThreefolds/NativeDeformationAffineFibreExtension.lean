import FanoThreefolds.NativeDeformationCompleteAlgebra
import FanoThreefolds.NativeDeformationCompletionResidue
import StacksFrontier.RingTheory.AdicCompletion.NoetherianRing.PowerSeriesSurjection

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.SheafOfModules (pullbackPicardHom)
universe u
namespace FanoThreefolds.PanelF.Claude20261208


/-- Extend finitely many actual fibre classes at one rational point of an
affine base onto a single finitely generated subalgebra of the completion.
The algebra and both triangles of the fibre inclusion are retained. -/
theorem finite_picard_extension_of_fibre_H2 {k A : Type u} [Field k]
    [CommRing A] [IsNoetherianRing A] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of A)) [IsProper f] [Smooth f]
    (φ : A →+* k) (hφ : Function.Surjective φ)
    (h₂ : ∀ c : CategoryTheory.Sheaf.H.{u}
      ((SheafOfModules.toSheaf (pullback f (Spec.map (CommRingCat.ofHom φ))).ringCatSheaf).obj
        (SheafOfModules.unit (pullback f (Spec.map (CommRingCat.ofHom φ))).ringCatSheaf)) 2, c = 0)
    (s : Finset (pullback f (Spec.map (CommRingCat.ofHom φ))).picardGroup) :
    ∃ S : Subalgebra A (AdicCompletion (RingHom.ker φ) A), S.FG ∧
      ∃ yS : Spec (.of k) ⟶ Spec (.of S),
        yS ≫ Spec.map (CommRingCat.ofHom (algebraMap A S)) = Spec.map (CommRingCat.ofHom φ) ∧
        ∃ j : pullback f (Spec.map (CommRingCat.ofHom φ)) ⟶
              pullback f (Spec.map (CommRingCat.ofHom (algebraMap A S))),
          j ≫ pullback.fst _ _ = pullback.fst _ _ ∧
          j ≫ pullback.snd _ _ = pullback.snd _ _ ≫ yS ∧
          ∀ c ∈ s, ∃ a, pullbackPicardHom j a = c := by
  let m := RingHom.ker φ
  let R := AdicCompletion m A
  letI : m.IsMaximal := RingHom.ker_isMaximal_of_surjective φ hφ
  let a : R →+* k := completionEvaluation φ
  have hk : RingHom.ker a = m.map (algebraMap A R) := completionEvaluation_ker φ
  letI : IsNoetherianRing R := Stacks.AdicCompletion.NoetherianRing.solution m
  letI : (RingHom.ker a).IsMaximal := by
    rw [hk]
    exact completion_isMaximal₄₇ m
  letI : IsAdicComplete (RingHom.ker a) R := by
    rw [hk]
    exact completion_isAdicComplete₄₇ m
  exact finite_picard_extension_from_complete_algebra f φ a
    (completionEvaluation_surjective φ hφ) (completionEvaluation_comp φ) h₂ s

end FanoThreefolds.PanelF.Claude20261208
