import Negativity.TargetInterface
import Mathlib.AlgebraicGeometry.FunctionField

/-! The given birational morphism sends the source generic point to the
target generic point, as witnessed by its actual dense-open restriction. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem birationalMorphism_maps_genericPoint
    {Y X : Scheme.{u}} [IsIntegral Y] [IsIntegral X]
    (f : Y ⟶ X) (hf : IsBirationalMorphism f) :
    f.base (genericPoint Y) = genericPoint X := by
  obtain ⟨e, he⟩ := hf
  haveI : Nonempty e.source := ⟨⟨_, e.dense_source.nonempty.choose_spec⟩⟩
  haveI : Nonempty e.target := ⟨⟨_, e.dense_target.nonempty.choose_spec⟩⟩
  let η : e.source.toScheme := genericPoint e.source.toScheme
  have hsource : e.source.ι.base η = genericPoint Y :=
    genericPoint_eq_of_isOpenImmersion e.source.ι
  have hiso : e.iso.hom.base η = genericPoint e.target.toScheme :=
    genericPoint_eq_of_isOpenImmersion e.iso.hom
  have htarget : e.target.ι.base (e.iso.hom.base η) = genericPoint X := by
    rw [hiso]
    exact genericPoint_eq_of_isOpenImmersion e.target.ι
  have hmap := congrArg (fun q : e.source.toScheme ⟶ X => q.base η) he
  change e.target.ι.base (e.iso.hom.base η) =
    f.base (e.source.ι.base η) at hmap
  rw [hsource] at hmap
  exact hmap.symm.trans htarget

end Negativity
