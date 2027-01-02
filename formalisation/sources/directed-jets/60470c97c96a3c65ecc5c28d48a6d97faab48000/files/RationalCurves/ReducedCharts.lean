import RationalCurves.DirectedClosure

/-! Identify a reduced closed subscheme locally from the closure of
a single point. This applies without global regularity on the curve. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u
namespace RationalCurves.ClosedCharts
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {W Y Z T : Scheme.{u}} (j : W ⟶ T) (e : Y ⟶ T)
    (b : Z ⟶ W) [IsClosedImmersion e] [IsClosedImmersion b]
    [IsOpenImmersion j] [IsReduced Z] [IsReduced Y]

theorem by_range {X : Scheme.{u}} (ι : X ⟶ T) [IsClosedImmersion ι] [IsReduced X] :
    ι.ker = Scheme.IdealSheafData.vanishingIdeal ⟨Set.range ι,ι.isClosedEmbedding.isClosed_range⟩ := by
  have hs : ι.ker.support = ⟨Set.range ι,ι.isClosedEmbedding.isClosed_range⟩ := by
    apply TopologicalSpace.Closeds.ext
    rw [Scheme.Hom.support_ker,ι.isClosedEmbedding.isClosed_range.closure_eq]
    rfl
  rw [← hs,Scheme.IdealSheafData.vanishingIdeal_support]
  ext U : 2
  rw [Scheme.IdealSheafData.radical_ideal,Scheme.Hom.ker_apply]
  symm
  exact Ideal.radical_eq_iff.mpr
    ((RingHom.ker_isRadical_iff_reduced_of_surjective (Scheme.Hom.app_surjective ι U U.2)).mpr
      inferInstance)

theorem same_ideal (p : Z) (hp : closure {p} = Set.univ)
    (h : Set.range e = closure {j (b p)}) :
    (pullback.fst j e).ker = b.ker := by
  have he : j ⁻¹' (Set.range e) = Set.range b := by
    rw [h,← Set.image_singleton,← j.isOpenEmbedding.isEmbedding.closure_eq_preimage_closure_image]
    rw [← Set.image_singleton,
      b.isClosedEmbedding.isClosedMap.closure_image_eq_of_continuous b.continuous, hp,Set.image_univ]
  letI := isReduced_of_isOpenImmersion (pullback.snd j e)
  rw [by_range (pullback.fst j e),by_range b]
  congr 1
  apply TopologicalSpace.Closeds.ext
  exact (Scheme.Pullback.range_fst j e).trans he

def iso (p : Z) (hp : closure {p} = Set.univ) (h : Set.range e = closure {j (b p)}) :
    Z ≅ pullback j e :=
  let H := same_ideal j e b p hp h
  letI := IsClosedImmersion.isIso_lift _ _ H
  asIso (IsClosedImmersion.lift _ _ H.le)

theorem iso_fst (p : Z) (hp : closure {p} = Set.univ) (h : Set.range e = closure {j (b p)}) :
    (iso j e b p hp h).hom ≫ pullback.fst j e = b :=
  IsClosedImmersion.lift_fac _ _ _

end
end RationalCurves.ClosedCharts
