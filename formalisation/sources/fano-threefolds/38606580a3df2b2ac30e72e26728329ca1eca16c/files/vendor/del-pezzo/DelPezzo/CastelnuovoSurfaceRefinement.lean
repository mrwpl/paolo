import DelPezzo.CastelnuovoSurfaceLocus
import DelPezzo.CastelnuovoIncidenceRuling
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.LocusBaseChange

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace DelPezzo

/-- A smooth field-valued member of a proper flat family has a smooth open
neighbourhood on the base. -/
theorem exists_mem_open_smooth_of_cartesian_member {Z B T : Scheme.{u}}
    (q : Z ⟶ B) [IsProper q] [LocallyOfFinitePresentation q] [Flat q]
    {k : Type u} [Field k] (t : Spec (.of k) ⟶ B) (i : T ⟶ Z) (g : T ⟶ Spec (.of k))
    (h : IsPullback i g q t) [Smooth g] (s : Spec (.of k)) :
    ∃ U : B.Opens, t s ∈ U ∧ Smooth (q ∣_ U) := by
  let U : B.Opens := ⟨(q '' (q.smoothLocus : Set Z)ᶜ)ᶜ,
    (q.isClosedMap _ q.smoothLocus.2.isClosed_compl).isOpen_compl⟩
  refine ⟨U, ?_, ?_⟩
  · rintro ⟨z, hbad, he⟩
    have hz : z ∈ Set.range (pullback.fst q t) := by
      rw [Scheme.Pullback.range_fst]
      exact ⟨s, he.symm⟩
    obtain ⟨w, hw⟩ := hz
    have hi : i (h.isoPullback.inv w) = z := by
      rw [← Scheme.Hom.comp_apply, h.isoPullback_inv_fst, hw]
    have hgood : h.isoPullback.inv w ∈ i ⁻¹ᵁ q.smoothLocus := by
      rw [← Scheme.Hom.smoothLocus_eq_preimage_of_isPullback h (Or.inl inferInstance),
        g.smoothLocus_eq_top]
      trivial
    exact hbad (hi ▸ hgood)
  · rw [← Scheme.Hom.smoothLocus_eq_top_iff,
      Scheme.Hom.smoothLocus_eq_preimage_of_isPullback (isPullback_morphismRestrict q U).flip
        (Or.inl inferInstance)]
    refine eq_top_iff.mpr fun z _ => ?_
    change z.1 ∈ q.smoothLocus
    by_contra hz
    exact z.2 ⟨z.1, hz, rfl⟩

/-- Refine an existing smooth proper neighbourhood of an integral surface to an open
of the original base on which all field-valued fibres are geometrically integral surfaces.
The cartesian squares in the conclusion are for the original, unrestricted family. -/
theorem exists_open_surface_fibres_on_smooth_proper_locus {Z B T : Scheme.{u}}
    (f : Z ⟶ B) {k : Type u} [Field k] [IsAlgClosed k] (b : Spec (.of k) ⟶ B)
    (i : T ⟶ Z) (s : T ⟶ Spec (.of k)) (hi : IsPullback i s f b) [IsIntegral T]
    (hd : topologicalKrullDim T = 2) (V : B.Opens) (hb : b (IsLocalRing.closedPoint k) ∈ V)
    [Smooth (f ∣_ V)] [IsProper (f ∣_ V)] :
    ∃ U : B.Opens, b (IsLocalRing.closedPoint k) ∈ U ∧ Smooth (f ∣_ U) ∧ IsProper (f ∣_ U) ∧
      ∀ (K : Type u) [Field K] (p : Spec (.of K) ⟶ B) (Y : Scheme.{u})
        (j : Y ⟶ Z) (t : Y ⟶ Spec (.of K)), IsPullback j t f p →
          p (IsLocalRing.closedPoint K) ∈ U →
          IsProper t ∧ Smooth t ∧ GeometricallyIntegral t ∧ IsIntegral Y ∧ topologicalKrullDim Y = 2 := by
  obtain ⟨bV, iV, hbV, _, hiV⟩ := exists_isPullback_member_restrict f b s i hi V hb
  obtain ⟨W, hbW, hW⟩ := exists_mem_open_smooth_integral_surface_fibres (f ∣_ V) bV iV s hiV hd
  let U := V.ι ''ᵁ W
  have hbase : b (IsLocalRing.closedPoint k) ∈ U :=
    ⟨bV _, hbW, congrArg (fun g : Spec (.of k) ⟶ B => g (IsLocalRing.closedPoint k)) hbV⟩
  have hs := IsZariskiLocalAtTarget.restrict (P := @Smooth) (inferInstance : Smooth (f ∣_ V)) W
  have hp := IsZariskiLocalAtTarget.restrict (P := @IsProper) (inferInstance : IsProper (f ∣_ V)) W
  refine ⟨U, hbase, (MorphismProperty.arrow_mk_iso_iff @Smooth (morphismRestrictRestrict f V W)).mp hs,
    (MorphismProperty.arrow_mk_iso_iff @IsProper (morphismRestrictRestrict f V W)).mp hp, ?_⟩
  intro K _ p Y j t h hmem
  let z := IsLocalRing.closedPoint K
  obtain ⟨pV, jV, hpV, _, hjV⟩ := exists_isPullback_member_restrict f p t j h V (V.ι_image_le W hmem)
  obtain ⟨y, hy, hyz⟩ := hmem
  have hy' : pV z = y := V.ι.isOpenEmbedding.injective
    ((congrArg (fun g : Spec (.of K) ⟶ B => g z) hpV).trans hyz.symm)
  exact hW K pV Y jV t hjV (hy'.symm ▸ hy)

end DelPezzo
