import Negativity.SurfaceExceptionalClosedFiberQuasiFinite
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-! Zariski Main's open immersion of the quasi-finite locus into the
relative normalization preserves codimension at each quasi-finite point.
This is the precise bridge needed to rule out a closed exceptional prime
once the relative normalization is identified with a normal target. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem quasiFiniteAt_coheight_toNormalization
    {Y X : Scheme.{u}} (f : Y ⟶ X) [IsProper f]
    (y : Y) (hy : f.QuasiFiniteAt y) :
    coheight ((f.toNormalization).base y) = coheight y := by
  let q : f.quasiFiniteLocus.toScheme := ⟨y, hy⟩
  have hsource := coheight_eq_of_isOpenImmersion
    (x := q) f.quasiFiniteLocus.ι
  have htarget := coheight_eq_of_isOpenImmersion
    (x := q) (f.quasiFiniteLocus.ι ≫ f.toNormalization)
  exact htarget.trans hsource.symm

theorem closed_codim_one_toNormalization_codim_one
    {Y X : Scheme.{u}} [IsIntegral Y] [IsIntegral X]
    (f : Y ⟶ X) [IsProper f]
    (hf : IsBirationalMorphism f) (y : Y)
    (hy : coheight y = 1)
    (hyclosed : IsClosed ({y} : Set Y))
    (hxng : f.base y ≠ genericPoint X) :
    coheight ((f.toNormalization).base y) = 1 := by
  rw [quasiFiniteAt_coheight_toNormalization f y
    (closed_codim_one_quasiFiniteAt_of_nongeneric_image
      f hf y hy hyclosed hxng)]
  exact hy

end Negativity
