import RationalCurves.UntwistProduct
import RationalCurves.LineInjectionDegree
import RationalCurves.AnnihilatorSheaf

/-! A line of strictly positive degree does not inject into a
trivial bundle. Its coordinate maps would all vanish. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open CategoryTheory.MonoidalCategory CategoryTheory.Limits TopologicalSpace Opposite
open scoped AlgebraicGeometry
universe u
namespace RationalCurves.Ambient
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3600

namespace Arrows
variable {Z : Scheme.{u}}

open CurveDegree
variable {K : Type u} [Field K] (R : AlgebraicGeometry.Proj.SchemeOver K)
    [IsIntegral R.scheme] [IsNoetherian R.scheme] [IsProper R.toBase]
    (hR : topologicalKrullDim R.scheme ≤ 1)
    (T : R.scheme.Modules) [T.IsLineBundle]

theorem to_unit_zero (hn : deg R hR T < 0) (f : dual T ⟶ 𝟙_ R.scheme.Modules) : f = 0 := by
  let F := tensorLeft T
  have : F.IsEquivalence := equiv T
  let g : 𝟙_ R.scheme.Modules ⟶ T := (pair T).inv ≫ F.map f ≫ (ρ_ T).hom
  have hs : g.app ⊤ (1 : Γ(R.scheme,⊤)) = 0 := by
    by_contra he
    exact hn.not_ge (nonnegative R hR T _ he)
  have hg : g = 0 := by
    apply unit_hom_ext
    intro U
    have e := Pfaffian.res_apply g (le_top : U ≤ ⊤) (1 : Γ(R.scheme,⊤))
    rw [hs] at e
    have h1 : (𝟙_ R.scheme.Modules).res (le_top : U ≤ ⊤) (1 : Γ(R.scheme,⊤)) =
        (1 : Γ(R.scheme,U)) := map_one (R.scheme.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom
    rw [h1] at e
    exact e.trans (map_zero (T.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom)
  apply F.map_injective
  rw [F.map_zero]
  apply (cancel_epi (pair T).inv).mp
  apply (cancel_mono (ρ_ T).hom).mp
  rw [Category.assoc,comp_zero,zero_comp]
  exact hg

theorem obstruction (k : ℕ) (f : dual T ⟶ ⨁ fun _ : Fin k => 𝟙_ R.scheme.Modules)
    [Mono f] : 0 ≤ deg R hR T := by
  by_contra! hn
  have hf : f = 0 := by
    refine biproduct.hom_ext _ _ (fun i => ?_)
    rw [zero_comp]
    exact to_unit_zero R hR T hn _
  have hd : 𝟙 (dual T) = 0 := (cancel_mono f).mp (by rw [Category.id_comp,zero_comp,hf])
  have := equiv T
  have ht := congrArg (tensorLeft T).map hd
  rw [CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_zero] at ht
  have hu : 𝟙 (𝟙_ R.scheme.Modules) = 0 := by
    apply (cancel_epi (pair T).hom).mp
    rw [Category.comp_id,comp_zero,← Category.id_comp (pair T).hom]
    change 𝟙 ((tensorLeft T).obj (dual T)) ≫ _ = _
    rw [ht,zero_comp]
  apply one_ne_zero (α := Γ(R.scheme,⊤))
  exact congrArg (fun g : 𝟙_ R.scheme.Modules ⟶ 𝟙_ R.scheme.Modules =>
    g.app ⊤ (1 : Γ(R.scheme,⊤))) hu

end Arrows
end
end RationalCurves.Ambient
