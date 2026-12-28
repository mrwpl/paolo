import RationalCurves.FibreGeneration
import RationalCurves.ProjectionSections

/-! Apply absolute Serre vanishing on the total space to the fixed
ideal of the fibre. Version 13 takes a sufficiently high power of an
integral multiple of the proposed ample rational twist. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TopologicalSpace Opposite
universe u
namespace RationalCurves.Fibre
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3600

variable {Y C : Scheme.{u}}

open scoped CategoryTheory.MonoidalCategory
open Filter
variable {K : Type u} [Field K] (g : Y ⟶ Spec (CommRingCat.of K)) [IsProper g]
  [IsIntegral Y] (p : Y ⟶ C) [Surjective p] (c : C) [(Point.I c).IsLineBundle]
  (hc : IsClosed ({c} : Set C)) (hne : ∃ y : C, y ≠ c)
  (L : Y.Modules) [L.IsLineBundle] (amp : IsAmple L)

include g hc hne amp in
theorem serre :
    ∀ᶠ n : ℕ in atTop, ∀ M : Y.Modules, M.IsLineBundle → (M ≅ tensorPow L n) →
      Function.Surjective ((restrict p c M).app ⊤) := by
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian g
  have : (J p c).IsLineBundle := inferInstance
  have := isCoherent_of_isLocallyFree (J p c)
  obtain ⟨b,hb⟩ :=
    sheafCohomology_tensor_pow_subsingleton_of_isAmple_of_isProper_over_noetherianRing
      g L amp (J p c)
  filter_upwards [eventually_ge_atTop b] with n hn
  intro M hM e
  have := injective p c M hc hne
  let T := moduleTensor M (J p c)
  let a : T ≅ Scheme.Modules.tensor (J p c) (tensorPow L n) :=
    tensorIsoTensorObj M (J p c) ≪≫ β_ M (J p c) ≪≫
      MonoidalCategory.whiskerLeftIso (J p c) e ≪≫ (tensorIsoTensorObj _ _).symm
  haveI : Subsingleton (Sheaf.H T.toAddCommGrpSheaf 1) :=
    Sheaf.subsingleton_H_of_iso (hF := hb n hn 1 one_pos)
      ((SheafOfModules.toSheaf Y.ringCatSheaf).mapIso a.symm) 1
  have h : Subsingleton (T.toAddCommGrpSheaf.H' 1 ⊤) :=
    (Sheaf.H'TopAddEquivOpens T.toAddCommGrpSheaf 1).toEquiv.subsingleton
  exact surjective_sections_of_hPrime_one _ (sequence p c M) ⊤ h

include g hc hne amp in
theorem generated :
    ∀ᶠ n : ℕ in atTop, ∀ M : Y.Modules, M.IsLineBundle → (M ≅ tensorPow L n) →
      ((pushforward p).obj M).IsFiniteType → SpansAt ((pushforward p).obj M) c := by
  filter_upwards [serre g p c hc hne L amp] with n hn
  intro M hM e hft
  have := injective p c M hc hne
  exact generates p c M hc (hn M hM e)

end
end RationalCurves.Fibre
