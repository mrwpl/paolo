import RationalCurves.FibreVanishing
import MiyaokaMori.AlgebraicGeometry.Modules.Pullback.ModulesProjectionFormulaHom

/-! The actual direct image of a twisted line, and generation on
the base via the projection formula. -/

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

theorem transport {A B : C.Modules} (e : A ≅ B) {c : C} (g : SpansAt A c) : SpansAt B c := by
  let f := moduleStalkMap C c e.hom
  have hf : Function.Surjective f := by
    intro t
    obtain ⟨U,hx,y,rfl⟩ := B.presheaf.exists_germ_eq t
    obtain ⟨s,hs⟩ := (ProjectiveSections.app_bijective e.hom U).surjective y
    exact ⟨A.presheaf.germ U c hx s,(moduleStalkMap_germ C c e.hom U hx s).trans
      (congrArg (B.presheaf.germ U c hx) hs)⟩
  unfold SpansAt at *
  apply top_unique
  rw [← LinearMap.range_eq_top.mpr hf,← Submodule.map_top,← g,Submodule.map_span]
  refine Submodule.span_mono ?_
  rintro _ ⟨_,⟨s,rfl⟩,rfl⟩
  exact ⟨e.hom.app ⊤ s,(moduleStalkMap_germ C c e.hom ⊤ trivial s).symm⟩

variable (p : Y ⟶ C) (M : Y.Modules) (B : C.Modules) [B.IsLineBundle]

abbrev adjusted := moduleTensor M ((Scheme.Modules.pullback p).obj B)

def projection :
    moduleTensor ((pushforward p).obj M) B ≅ (pushforward p).obj (adjusted p M B) :=
  tensorIsoTensorObj _ _ ≪≫ β_ _ _ ≪≫ projectionFormulaIso p B M ≪≫
    (pushforward p).mapIso ((β_ _ _) ≪≫ (tensorIsoTensorObj _ _).symm)

variable {K : Type u} [Field K] (g : Y ⟶ Spec (CommRingCat.of K)) [IsProper g]
  [IsIntegral Y] [Surjective p] (c : C) [(Point.I c).IsLineBundle]
  (hc : IsClosed ({c} : Set C)) (hne : ∃ y : C, y ≠ c)
  (L : Y.Modules) [L.IsLineBundle] (amp : IsAmple L)

include g hc hne amp in
theorem generation_twist :
    ∀ᶠ n : ℕ in atTop, ∀ (M : Y.Modules) (B : C.Modules), M.IsLineBundle → B.IsLineBundle →
      (adjusted p M B ≅ tensorPow L n) →
      (moduleTensor ((pushforward p).obj M) B).IsFiniteType →
      SpansAt (moduleTensor ((pushforward p).obj M) B) c := by
  filter_upwards [generated g p c hc hne L amp] with n hn
  intro M B hM hB e hf
  let a := projection p M B
  have h : (adjusted p M B).IsLineBundle :=
    inferInstanceAs (Scheme.Modules.tensor M ((Scheme.Modules.pullback p).obj B)).IsLineBundle
  exact transport a.symm (hn _ h e (isFiniteType_of_iso a hf))

end
end RationalCurves.Fibre
