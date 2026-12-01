import Negativity.PushforwardSemanticGenericPoint
import Mathlib.AlgebraicGeometry.OpenImmersion

/-! The actual generic-stalk map of the given birational morphism is an
isomorphism. The proof uses the witnessing dense-open isomorphism and the
stalk-map composition law, not an abstract field-equivalence oracle. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem birationalMorphism_generic_stalkMap_isIso
    {Y X : Scheme.{u}} [IsIntegral Y] [IsIntegral X]
    (f : Y ⟶ X) (hf : IsBirationalMorphism f) :
    IsIso (f.stalkMap (genericPoint Y)) := by
  obtain ⟨e, he⟩ := hf
  haveI : Nonempty e.source := ⟨⟨_, e.dense_source.nonempty.choose_spec⟩⟩
  let η : e.source.toScheme := genericPoint e.source.toScheme
  have hsource : e.source.ι.base η = genericPoint Y :=
    genericPoint_eq_of_isOpenImmersion e.source.ι
  have hcomp : IsIso ((e.source.ι ≫ f).stalkMap η) := by
    rw [← he, Scheme.Hom.stalkMap_comp]
    haveI : IsIso (e.target.ι.stalkMap (e.iso.hom.base η)) := inferInstance
    haveI : IsIso (e.iso.hom.stalkMap η) := inferInstance
    exact IsIso.comp_isIso' (inferInstance : IsIso (e.target.ι.stalkMap (e.iso.hom.base η)))
      (inferInstance : IsIso (e.iso.hom.stalkMap η))
  rw [Scheme.Hom.stalkMap_comp] at hcomp
  have hmap : IsIso (f.stalkMap (e.source.ι.base η)) := by
    haveI hcomp' : IsIso (f.stalkMap (e.source.ι.base η) ≫
        e.source.ι.stalkMap η) := hcomp
    exact IsIso.of_isIso_comp_right (f.stalkMap (e.source.ι.base η))
      (e.source.ι.stalkMap η)
  rw [hsource] at hmap
  exact hmap

end Negativity
