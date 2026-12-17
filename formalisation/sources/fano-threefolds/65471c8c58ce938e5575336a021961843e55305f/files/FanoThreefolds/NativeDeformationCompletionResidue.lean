import FanoThreefolds.ClaudeDeformationInvariantsUnit47

universe u
namespace FanoThreefolds.PanelF.Claude20261208

variable {A k : Type u} [CommRing A] [Field k]

/-- Evaluation at a rational point extends to its completed local base. -/
noncomputable def completionEvaluation (y : A →+* k) : AdicCompletion (RingHom.ker y) A →+* k :=
  y.kerLift.comp
    (AdicCompletion.evalOneₐ (RingHom.ker y)).toRingHom

theorem completionEvaluation_comp (y : A →+* k) :
    (completionEvaluation y).comp (algebraMap A (AdicCompletion (RingHom.ker y) A)) = y := by
  rw [completionEvaluation, RingHom.comp_assoc, AdicCompletion.evalOneₐ_comp_algebraMap_eq_mk]
  rfl

theorem completionEvaluation_surjective (y : A →+* k) (hy : Function.Surjective y) :
    Function.Surjective (completionEvaluation y) := by
  intro c
  obtain ⟨a, rfl⟩ := hy c
  exact ⟨algebraMap A _ a, DFunLike.congr_fun (completionEvaluation_comp y) a⟩

theorem completionEvaluation_ker [IsNoetherianRing A] (y : A →+* k) :
    RingHom.ker (completionEvaluation y) =
      (RingHom.ker y).map (algebraMap A (AdicCompletion (RingHom.ker y) A)) := by
  rw [← AdicCompletion.ker_evalOneₐ_eq_map _ (RingHom.ker y).fg_of_isNoetherianRing]
  apply Ideal.ext
  intro c
  change y.kerLift (AdicCompletion.evalOneₐ _ c) = 0 ↔ AdicCompletion.evalOneₐ _ c = 0
  exact map_eq_zero_iff _ (RingHom.kerLift_injective y)

end FanoThreefolds.PanelF.Claude20261208
