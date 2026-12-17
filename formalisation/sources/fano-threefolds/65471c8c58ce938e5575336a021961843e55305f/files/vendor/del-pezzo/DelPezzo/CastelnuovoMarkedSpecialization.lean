import DelPezzo.CastelnuovoEulerFieldDescent
import StacksFrontier.AlgebraicGeometry.Limits.NoetherianValuativeCriterion.DiscreteValuationSpecialization
import StacksFrontier.AlgebraicGeometry.Quot.StableReduction.Glueing.SemilocalDedekind

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

namespace DelPezzo

noncomputable section

/-- Descent of the two Euler values for an arbitrary cartesian presentation of a
field extension. The field map is recovered from the given map of spectra. -/
theorem hasEulerLineBundle_of_cartesian_fieldExtension {P : ℤ → ℤ → Prop}
    {k K : Type u} [Field k] [IsAlgClosed k] [Field K] {X Y : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [Smooth f] [IsProper f]
    (σ : Spec (.of K) ⟶ Spec (.of k)) (g : Y ⟶ X) (s : Y ⟶ Spec (.of K))
    (pb : IsPullback g s f σ) (h : HasEulerLineBundle P s) : HasEulerLineBundle P f := by
  letI : Algebra k K := (Spec.preimage σ).hom.toAlgebra
  let ρ := Spec.map (CommRingCat.ofHom (algebraMap k K))
  have hρ : ρ = σ := Spec.map_preimage _
  have b : IsPullback s g ρ f := by
    rw [hρ]
    exact pb.flip
  exact hasEulerLineBundle_of_fieldExtension k K f
    (hasEulerLineBundle_of_iso _ s b.isoPullback.symm b.isoPullback_inv_fst h)

/-- The generic residue-field point of a DVR factors through any chosen fraction field. -/
private theorem exists_factor_genericPoint_of_fractionField
    (R F : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field F]
    [Algebra R F] [IsFractionRing R F] :
    let S := Spec (.of R)
    let η := genericPoint S
    ∃ u : Spec (S.residueField η) ⟶ Spec (.of F),
      u ≫ Spec.map (CommRingCat.ofHom (algebraMap R F)) = S.fromSpecResidueField η := by
  intro S η
  let j := Spec.map (CommRingCat.ofHom (algebraMap R F))
  have hfin : {m : Ideal R | m.IsMaximal}.Finite :=
    (Set.finite_singleton (IsLocalRing.maximalIdeal R)).subset
      (fun _ hm => IsLocalRing.eq_maximalIdeal hm)
  letI : IsOpenImmersion j := Stacks.Models.isOpenImmersion_specMap_of_isFractionRing hfin F
  have h : Set.range (S.fromSpecResidueField η) ⊆ Set.range j := by
    rw [show Set.range j = {p : PrimeSpectrum R | p.asIdeal = ⊥} from
      Stacks.Models.range_specMap_of_isFractionRing F]
    rintro _ ⟨v, rfl⟩
    rw [S.fromSpecResidueField_apply]
    exact congrArg PrimeSpectrum.asIdeal (genericPoint_eq_bot_of_affine (.of R))
  exact ⟨IsOpenImmersion.lift j _ h, IsOpenImmersion.lift_fac j _ h⟩

/-- A field-valued point supported at a rational section factors through that section. -/
private theorem exists_factor_of_rationalSection {k K : Type u} [Field k] [Field K] {B : Scheme.{u}}
    (p : B ⟶ Spec (.of k)) (b : Spec (.of k) ⟶ B) (hb : b ≫ p = 𝟙 _)
    (v : Spec (.of K) ⟶ B) (hv : v (IsLocalRing.closedPoint K) = b (IsLocalRing.closedPoint k)) :
    ∃ σ : Spec (.of K) ⟶ Spec (.of k), σ ≫ b = v := by
  letI : IsClosedImmersion b := isClosedImmersion_of_comp_eq_id p b hb
  letI : Surjective (pullback.snd b v) := ⟨fun y => by
    have h : b (IsLocalRing.closedPoint k) = v y := by
      rw [Subsingleton.elim y (IsLocalRing.closedPoint K), hv]
    obtain ⟨z, _, hz⟩ := Scheme.Pullback.exists_preimage_pullback _ _ h
    exact ⟨z, hz⟩⟩
  letI : IsIso (pullback.snd b v) := isIso_of_isClosedImmersion_of_surjective _
  exact ⟨inv (pullback.snd b v) ≫ pullback.fst b v, by
    rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]⟩

set_option maxHeartbeats 800000 in
/-- Specialization from a finite-type marking to any specified rational fibre in
the closure of its image preserves an attained numerical condition on χ(L) and χ(O). -/
theorem hasEulerLineBundle_of_mem_closure_marking {P : ℤ → ℤ → Prop}
    {k : Type u} [Field k] [IsAlgClosed k] {B C Z X : Scheme.{u}} [IsLocallyNoetherian B]
    (p : B ⟶ Spec (.of k)) (f : Z ⟶ B) [Smooth f] [IsProper f]
    (m : C ⟶ B) [LocallyOfFiniteType m] [QuasiCompact m]
    (b : Spec (.of k) ⟶ B) (hb : b ≫ p = 𝟙 _)
    (hcl : b (IsLocalRing.closedPoint k) ∈ closure (Set.range m.base))
    (i : X ⟶ Z) (s : X ⟶ Spec (.of k)) (hi : IsPullback i s f b)
    (hmarked : ∀ (K : Type u) [Field K] (t : Spec (.of K) ⟶ C) (U : Scheme.{u})
      (j : U ⟶ Z) (a : U ⟶ Spec (.of K)), IsPullback j a f (t ≫ m) → HasEulerLineBundle P a) :
    HasEulerLineBundle P s := by
  letI : IsProper s := MorphismProperty.of_isPullback (P := @IsProper) hi inferInstance
  letI : Smooth s := MorphismProperty.of_isPullback (P := @Smooth) hi inferInstance
  obtain ⟨D⟩ := nonempty_discreteValuationSpecialization m _ hcl
  let S := Spec (.of D.valuationRing)
  let η := genericPoint S
  let z : S := IsLocalRing.closedPoint D.valuationRing
  let tη := S.fromSpecResidueField η
  let tz := S.fromSpecResidueField z
  let fR := pullback.snd f D.toTarget
  let jR := pullback.fst f D.toTarget
  let hR := IsPullback.of_hasPullback f D.toTarget
  let aη := fR.fiberToSpecResidueField η
  let az := fR.fiberToSpecResidueField z
  let κ : Type u := ToType (S.residueField z)
  letI : Field κ := inferInstanceAs (Field (ToType (S.residueField z)))
  obtain ⟨w, hw⟩ := exists_factor_genericPoint_of_fractionField D.valuationRing D.fractionField
  have hη : tη ≫ D.toTarget = (w ≫ D.toSource) ≫ m := by
    refine (congrArg (· ≫ D.toTarget) hw.symm).trans ?_
    exact (Category.assoc _ _ _).trans ((congrArg (w ≫ ·) D.commutes).trans (Category.assoc _ _ _).symm)
  have hm : IsPullback (fR.fiberι η ≫ jR) aη f ((w ≫ D.toSource) ≫ m) := by
    rw [← hη]
    exact (IsPullback.of_hasPullback fR tη).paste_horiz hR
  have hgen := hmarked _ (w ≫ D.toSource) _ _ _ hm
  have hclosed := hasEulerLineBundle_specialFibre_of_genericFibre_dvr fR hgen
  have hz : (tz ≫ D.toTarget) (IsLocalRing.closedPoint κ) =
      b (IsLocalRing.closedPoint k) := by
    exact (congrArg (fun t : S => D.toTarget t)
      (S.fromSpecResidueField_apply z (IsLocalRing.closedPoint κ))).trans D.maps_closedPoint
  obtain ⟨σ, hσ⟩ := exists_factor_of_rationalSection (K := κ) p b hb (tz ≫ D.toTarget) hz
  have hsp : IsPullback (fR.fiberι z ≫ jR) az f (σ ≫ b) := by
    apply (congrArg (fun v => IsPullback (fR.fiberι z ≫ jR) az f v) hσ).mpr
    exact (IsPullback.of_hasPullback fR tz).paste_horiz hR
  exact hasEulerLineBundle_of_cartesian_fieldExtension (K := κ) s σ _ az (hsp.of_right' hi) hclosed

end

end DelPezzo
