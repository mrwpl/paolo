import Negativity.SurfaceExceptionalQuasiFiniteCodim
import Negativity.SurfaceExceptionalClosureDimExact

/-! If the relative normalization of a proper birational surface map is
the normal target, Zariski Main excludes closed exceptional prime points.
The resulting actual fiber-point closure is a proper integral curve. The
relative-normalization isomorphism remains a separate algebraic theorem. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem exceptional_prime_not_closed_of_relativeNormalization_iso
    {Y X : Scheme.{u}} [IsIntegral Y] [IsIntegral X]
    (f : Y ⟶ X) [IsProper f] (hf : IsBirationalMorphism f)
    [IsIso f.fromNormalization]
    (y : Y) (hy : coheight y = 1)
    (hex : coheight (f.base y) ≠ 1) :
    ¬ IsClosed ({y} : Set Y) := by
  intro hyclosed
  have hxng : f.base y ≠ genericPoint X := by
    intro hgeneric
    have hsource := birational_preimage_genericPoint_eq_genericPoint f hf y hgeneric
    have hzero : coheight y = 0 := by
      rw [hsource]
      exact coheight_top Y
    exact one_ne_zero (hy.symm.trans hzero)
  have hnorm := closed_codim_one_toNormalization_codim_one
    f hf y hy hyclosed hxng
  have hfactor : (f.fromNormalization).base ((f.toNormalization).base y) = f.base y := by
    simpa only [Scheme.Hom.comp_apply] using
      congrArg (fun g : Y ⟶ X => g.base y) f.toNormalization_fromNormalization
  have hcodim := coheight_eq_of_isOpenImmersion
    (x := (f.toNormalization).base y) f.fromNormalization
  apply hex
  calc
    coheight (f.base y) =
        coheight ((f.fromNormalization).base ((f.toNormalization).base y)) := by rw [hfactor]
    _ = coheight ((f.toNormalization).base y) := hcodim
    _ = 1 := hnorm

theorem exceptional_prime_fiberPointClosure_isCurve_of_relativeNormalization_iso
    {Y X : Scheme.{u}} [IsIntegral Y] [IsIntegral X]
    (hX : krullDim X = 2) (hY : krullDim Y = 2)
    (f : Y ⟶ X) [IsProper f] (hf : IsBirationalMorphism f)
    [IsIso f.fromNormalization]
    (y : Y) (hy : coheight y = 1)
    (hex : coheight (f.base y) ≠ 1) :
    krullDim (fiberPointClosure f y) = 1 := by
  have hxclosed := exceptional_prime_image_isClosed_of_dim_two hX f hf y hy hex
  have hynotclosed := exceptional_prime_not_closed_of_relativeNormalization_iso
    f hf y hy hex
  exact fiberPointClosure_krullDim_eq_one_of_not_closed
    f hY y hy hxclosed hynotclosed

end Negativity
