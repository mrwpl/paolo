import Negativity.SurfaceExceptionalIsolatedTopological
import Negativity.SurfaceExceptionalGenericFiber
import Negativity.DegreeProperCurveNoetherian
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-! A closed codimension-one source point over a nongeneric point of a
birational target is isolated in its fiber.  The conclusion is the actual
pointwise quasi-finiteness property, without a finite-neighborhood claim. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Order Set TopologicalSpace

namespace Negativity

universe u

theorem closed_codim_one_quasiFiniteAt_of_nongeneric_image
    {Y X : Scheme.{u}} [IsIntegral Y] [IsIntegral X]
    (f : Y ⟶ X) [IsProper f]
    (hf : IsBirationalMorphism f) (y : Y)
    (hy : coheight y = 1)
    (hyclosed : IsClosed ({y} : Set Y))
    (hxng : f.base y ≠ genericPoint X) :
    f.QuasiFiniteAt y := by
  let x := f.base y
  have hproper : IsProper (f.fiberToSpecResidueField x) := by
    unfold Scheme.Hom.fiberToSpecResidueField
    exact IsProper.isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback f (X.fromSpecResidueField x)) inferInstance
  letI : IsProper (f.fiberToSpecResidueField x) := hproper
  letI : IsNoetherian (f.fiber x) :=
    @noetherian_of_proper_over_field (X.residueField x)
      inferInstance (f.fiber x) (f.fiberToSpecResidueField x) hproper
  letI : PartialOrder Y := specializationOrder Y
  letI : PartialOrder (f.fiber x) := specializationOrder (f.fiber x)
  have hfiberclosed : IsClosed ({f.asFiber y} : Set (f.fiber x)) := by
    have hpre : IsClosed ((f.fiberι x) ⁻¹' ({y} : Set Y)) :=
      hyclosed.preimage (f.fiberι x).continuous
    have hpre_eq : (f.fiberι x) ⁻¹' ({y} : Set Y) = {f.asFiber y} := by
      ext q
      constructor
      · intro hq
        have hq' : (f.fiberι x) q = y := hq
        have hq'' : (f.fiberι x) q = (f.fiberι x) (f.asFiber y) := by
          simpa [x] using hq'
        exact Set.mem_singleton_iff.mpr ((f.fiberι x).isEmbedding.injective hq'')
      · intro hq
        have hq' : q = f.asFiber y := Set.mem_singleton_iff.mp hq
        change (f.fiberι x) q = y
        rw [hq']
        exact f.fiberι_asFiber y
    rw [hpre_eq] at hpre
    exact hpre
  have hfibermax (q : f.fiber x)
      (hq : f.asFiber y ∈ closure ({q} : Set (f.fiber x))) :
      q = f.asFiber y := by
    have hle : f.asFiber y ≤ q := by
      rwa [closure_singleton_eq_Iic] at hq
    let z : Y := (f.fiberι x) q
    have hyz : y ≤ z := by
      have hspec : z ⤳ (f.fiberι x) (f.asFiber y) :=
        (f.fiberι x).isEmbedding.isInducing.specializes_iff.mpr hle
      change (f.fiberι x) (f.asFiber y) ≤ z at hspec
      simpa [z, x] using hspec
    by_contra hneq
    have hyzne : y ≠ z := by
      intro heq
      apply hneq
      apply (f.fiberι x).isEmbedding.injective
      simpa [z, x] using heq.symm
    have hyzlt : y < z := lt_of_le_of_ne hyz hyzne
    have hstep : coheight z + 1 ≤ coheight y := coheight_add_one_le hyzlt
    have hzero : coheight z = 0 := by
      rw [hy] at hstep
      have hle0 : coheight z ≤ (0 : ℕ∞) := by
        apply (ENat.add_le_add_iff_right (by norm_num : (1 : ℕ∞) ≠ ⊤)).mp
        simpa only [zero_add] using hstep
      exact le_antisymm hle0 (by positivity)
    have hzgen : z = genericPoint Y := (coheight_eq_zero.mp hzero).eq_top
    have hzx : f.base z = x := by
      have hrange : z ∈ Set.range (f.fiberι x) := ⟨q, rfl⟩
      rw [f.range_fiberι x] at hrange
      simpa only [Set.mem_preimage, Set.mem_singleton_iff] using hrange
    apply hxng
    calc
      f.base y = f.base z := hzx.symm
      _ = f.base (genericPoint Y) := by rw [hzgen]
      _ = genericPoint X := birationalMorphism_maps_genericPoint f hf
  exact Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mpr
    (isOpen_singleton_of_closed_and_no_generalizations
      (f.asFiber y) hfiberclosed hfibermax)

end Negativity
