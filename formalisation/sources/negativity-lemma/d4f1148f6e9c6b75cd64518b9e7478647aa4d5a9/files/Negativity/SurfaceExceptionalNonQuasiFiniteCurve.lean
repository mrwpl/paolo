import Negativity.SurfaceExceptionalClosedFiberQuasiFinite
import Negativity.SurfaceExceptionalClosedPoint

/-! A closed point of a proper surface fiber which is not quasi-finite has
a codimension-one generalization in that same fiber. Thus it lies on an
actual exceptional curve, without assuming connectedness of the fiber. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Order Set TopologicalSpace

namespace Negativity

universe u

theorem closed_nonquasiFinite_fiber_point_on_curve
    {Y X : Scheme.{u}} [IsIntegral Y] [IsIntegral X]
    (hY : krullDim Y = 2)
    (f : Y ⟶ X) [IsProper f] (hf : IsBirationalMorphism f)
    (z : Y) (hzclosed : IsClosed ({z} : Set Y))
    (hxng : f.base z ≠ genericPoint X)
    (hnq : ¬ f.QuasiFiniteAt z) :
    ∃ y : Y, coheight y = 1 ∧ f.base y = f.base z ∧
      z ∈ closure ({y} : Set Y) := by
  let x := f.base z
  have hproper : IsProper (f.fiberToSpecResidueField x) := by
    unfold Scheme.Hom.fiberToSpecResidueField
    exact IsProper.isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback f (X.fromSpecResidueField x)) inferInstance
  letI : IsProper (f.fiberToSpecResidueField x) := hproper
  letI : IsNoetherian (f.fiber x) :=
    @noetherian_of_proper_over_field (X.residueField x)
      inferInstance (f.fiber x) (f.fiberToSpecResidueField x) hproper
  have hclosed : IsClosed ({f.asFiber z} : Set (f.fiber x)) := by
    have hpre : IsClosed ((f.fiberι x) ⁻¹' ({z} : Set Y)) :=
      hzclosed.preimage (f.fiberι x).continuous
    have heq : (f.fiberι x) ⁻¹' ({z} : Set Y) = {f.asFiber z} := by
      ext q
      constructor
      · intro hq
        have hq' : (f.fiberι x) q = z := hq
        have hq'' : (f.fiberι x) q = (f.fiberι x) (f.asFiber z) := by
          simpa [x] using hq'
        exact Set.mem_singleton_iff.mpr ((f.fiberι x).isEmbedding.injective hq'')
      · intro hq
        have hq' : q = f.asFiber z := Set.mem_singleton_iff.mp hq
        change (f.fiberι x) q = z
        rw [hq']
        exact f.fiberι_asFiber z
    rw [heq] at hpre
    exact hpre
  have hnotopen : ¬ IsOpen ({f.asFiber z} : Set (f.fiber x)) :=
    fun ho => hnq (Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mpr ho)
  obtain ⟨q, hqspec, hqne⟩ :
      ∃ q : f.fiber x, f.asFiber z ∈ closure ({q} : Set (f.fiber x)) ∧
        q ≠ f.asFiber z := by
    by_contra h
    have hmax : ∀ q : f.fiber x,
        f.asFiber z ∈ closure ({q} : Set (f.fiber x)) → q = f.asFiber z := by
      intro q hq
      by_contra hne
      exact h ⟨q, hq, hne⟩
    exact hnotopen
      (isOpen_singleton_of_closed_and_no_generalizations
        (f.asFiber z) hclosed hmax)
  let y : Y := (f.fiberι x) q
  have hyx : f.base y = x := by
    have hrange : y ∈ Set.range (f.fiberι x) := ⟨q, rfl⟩
    rw [f.range_fiberι x] at hrange
    simpa only [Set.mem_preimage, Set.mem_singleton_iff] using hrange
  have hspec : z ∈ closure ({y} : Set Y) := by
    have hqspec' : q ⤳ f.asFiber z :=
      specializes_iff_mem_closure.mpr hqspec
    have hyspec := hqspec'.map (f.fiberι x).continuous
    exact specializes_iff_mem_closure.mp (by simpa [y, x] using hyspec)
  have hyne : y ≠ z := by
    intro heq
    apply hqne
    apply (f.fiberι x).isEmbedding.injective
    simpa [y, x] using heq
  have hync : ¬ IsClosed ({y} : Set Y) := by
    intro hc
    exact hyne (Set.mem_singleton_iff.mp (hc.closure_eq ▸ hspec)).symm
  have hyng : y ≠ genericPoint Y := by
    intro heq
    apply hxng
    calc
      f.base z = x := rfl
      _ = f.base y := hyx.symm
      _ = f.base (genericPoint Y) := by rw [heq]
      _ = genericPoint X := birationalMorphism_maps_genericPoint f hf
  exact ⟨y, coheight_eq_one_of_nongeneric_nonclosed_dim_two hY y hyng hync,
    hyx, hspec⟩

end Negativity
