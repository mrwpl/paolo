import DelPezzo.ContractionProposal
import MMP.AlgebraicGeometry.Positivity.NakaiMoishezonKleiman
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.FiniteDominant

open CategoryTheory AlgebraicGeometry TopologicalSpace
open MMP.Mori

universe u

namespace DelPezzo

/-- A closed embedding of full dimension in a finite-dimensional irreducible
space is surjective (extend a maximal chain by the ambient irreducible space). -/
theorem closedEmbedding_surjective_of_dimension {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [IrreducibleSpace X] {f : Y → X} (hf : Topology.IsClosedEmbedding f)
    {n : ℕ} (hX : topologicalKrullDim X ≤ n) (hY : (n : WithBot ℕ∞) ≤ topologicalKrullDim Y) :
    Function.Surjective f := by
  by_contra hns
  have hne : Set.range f ≠ Set.univ := fun h => hns (Set.range_eq_univ.mp h)
  obtain ⟨l, hl⟩ := Order.le_krullDim_iff.mp hY
  let φ : IrreducibleCloseds Y → IrreducibleCloseds X :=
    fun Z => ⟨f '' Z, Z.isIrreducible.image f hf.continuous.continuousOn,
      hf.isClosedMap _ Z.isClosed⟩
  have hφ : StrictMono φ := fun a b hab =>
    (hf.injective.image_strictMono : StrictMono (f '' ·)) (show (a : Set Y) < b from hab)
  let top : IrreducibleCloseds X :=
    ⟨Set.univ, IrreducibleSpace.isIrreducible_univ X, isClosed_univ⟩
  have hlt : φ l.last < top := by
    change f '' (l.last : Set Y) < Set.univ
    exact lt_of_le_of_lt (Set.image_subset_range f _) (Set.ssubset_univ_iff.mpr hne)
  have h := Order.LTSeries.length_le_krullDim ((l.map φ hφ).snoc top hlt)
  have hlen : ((l.map φ hφ).snoc top hlt).length = n + 1 := by
    change l.length + 1 = n + 1
    omega
  rw [hlen] at h
  have h2 := h.trans hX
  norm_cast at h2
  omega

/-- Surface specialization of projective Nakai. The curve premise quantifies
over every integral closed immersion, including singular curves. -/
theorem surface_nakai {k : Type u} [Field k] {S : Scheme.{u}}
    (sS : S ⟶ Spec (.of k)) [MMP.Mori.IsProjectiveVariety k sS]
    (hS : topologicalKrullDim S = 2)
    (L : S.Modules) [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L]
    [Stacks.Ample.IsInvertibleModule S L]
    (hL2 : 0 < sheafSelfIntersectionNumber k sS (𝟙 S) 2 hS.le L)
    (hdeg : ∀ (C : Scheme.{u}) (i : C ⟶ S) [IsClosedImmersion i] [IsIntegral C]
      [IsProper (i ≫ sS)] (hC : topologicalKrullDim C = 1), 0 < degreeOn k sS i hC.le L) :
    Stacks.Ample.IsAmple S L := by
  have hP : IsProjective sS := ((isProjectiveVariety_iff_isProjective' k sS).1 inferInstance).2
  refine isAmple_of_sheafSelfIntersectionNumber_pos_of_dim_pos k sS hP L
    fun V i _ _ d hd hd0 => ?_
  have hVS : topologicalKrullDim V ≤ 2 :=
    ((topologicalKrullDim_range_eq i).symm.le.trans (topologicalKrullDim_subspace_le S _)).trans
      hS.le
  have hd2 : d ≤ 2 := by
    rw [hd] at hVS
    exact_mod_cast hVS
  obtain rfl | rfl : d = 1 ∨ d = 2 := by omega
  · have hC : topologicalKrullDim V = 1 := by rw [hd]; rfl
    have h := hdeg V i hC
    rw [degreeOn_eq_invertibleCurveDegree, ← intersectionNumber_one_eq_invertibleCurveDegree] at h
    rw [sheafSelfIntersectionNumber, Snapper.sheafIntersectionNumber_eq_intersectionNumber]
    exact h
  · haveI : Surjective i := ⟨closedEmbedding_surjective_of_dimension i.isClosedEmbedding (n := 2)
      (by rw [hS]; rfl) (by rw [hd])⟩
    haveI : IsIso i := isIso_of_isClosedImmersion_of_surjective i
    letI : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian sS
    rw [sheafSelfIntersectionNumber, Snapper.sheafIntersectionNumber_eq_intersectionNumber,
      AlgebraicGeometry.intersectionNumber_eq_intersectionNumber_id k sS i 2 hd.le hS.le]
    rwa [sheafSelfIntersectionNumber, Snapper.sheafIntersectionNumber_eq_intersectionNumber] at hL2

end DelPezzo
