import DelPezzo.CastelnuovoFibreSpecialization
import DelPezzo.CastelnuovoPencilFlatLocus
import MMP.AlgebraicGeometry.MMP.Models
import StacksFrontier.AlgebraicGeometry.Scheme.Glueing.ProjectiveLineProjModel

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Stacks.Divisors Stacks.AlgebraicGeometry.ProjPolyChart

universe u

namespace DelPezzo

noncomputable section

/-- An MMP smooth rational curve provides the over-field isomorphism from the
polynomial projective line used to recognise the scheme-theoretic pencil fibre. -/
theorem polynomialProjectiveLineIso_of_isSmoothRationalCurve {k : Type u} [Field k]
    {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) (D : X.IdealSheafData)
    (hD : MMP.Mori.IsSmoothRationalCurve sX D) :
    ∃ e : AlgebraicGeometry.Proj (polyGrading k 1) ≅ D.subscheme,
      e.hom ≫ D.subschemeι ≫ sX = projToSpecCoeff k 1 := by
  obtain ⟨e, he⟩ := hD.2
  refine ⟨(projectiveLineIsoProj k).symm ≪≫ e, ?_⟩
  rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, he,
    ← projectiveLineIsoProj_hom_comp_projToSpecCoeff, Iso.inv_hom_id_assoc]

/-- A field-valued cartesian member is still a cartesian member after restricting
the family to an open containing its base point. -/
theorem exists_isPullback_member_restrict {Z B T : Scheme.{u}} {k : Type u} [Field k]
    (q : Z ⟶ B) (z : Spec (.of k) ⟶ B) (g : T ⟶ Spec (.of k)) (j : T ⟶ Z)
    (hj : IsPullback j g q z) (U : B.Opens) (hz : z (IsLocalRing.closedPoint k) ∈ U) :
    ∃ (zU : Spec (.of k) ⟶ U.toScheme) (jU : T ⟶ (q ⁻¹ᵁ U).toScheme),
      zU ≫ U.ι = z ∧ jU ≫ (q ⁻¹ᵁ U).ι = j ∧ IsPullback jU g (q ∣_ U) zU := by
  have hRange : Set.range z ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨v, rfl⟩
    rwa [Subsingleton.elim v (IsLocalRing.closedPoint k)]
  let zU := IsOpenImmersion.lift U.ι z hRange
  have hzU : zU ≫ U.ι = z := IsOpenImmersion.lift_fac U.ι z hRange
  let pr := (isPullback_morphismRestrict q U).flip
  have h : j ≫ q = (g ≫ zU) ≫ U.ι := by rw [Category.assoc, hzU, hj.w]
  let jU := pr.lift j (g ≫ zU) h
  have hfst : jU ≫ (q ⁻¹ᵁ U).ι = j := pr.lift_fst _ _ _
  refine ⟨zU, jU, hzU, hfst, IsPullback.of_right (h₁₂ := (q ⁻¹ᵁ U).ι) ?_ (pr.lift_snd _ _ _) pr⟩
  rwa [hfst, hzU]

/-- If the distinguished Cartier member is a projective line, some parameter open
through zero has integral incidence birational over the ground field to the projective
plane. The open is on the parameter line, so it retains the entire distinguished member. -/
theorem exists_zero_mem_open_integral_rational_affinePencil {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [Smooth sX] [IsProper sX]
    (D : X.IdealSheafData) [IsEffectiveCartierDivisor D] (t : Γ(modulesInvertibleSheaf D, ⊤))
    (e : AlgebraicGeometry.Proj (polyGrading k 1) ≅ D.subscheme)
    (he : e.hom ≫ D.subschemeι ≫ sX = projToSpecCoeff k 1) :
    let B := AffineSpace (ULift.{u} Unit) (Spec (.of k))
    let Z := affinePencilIncidence (modulesInvertibleSheaf D) (canonicalSection D) t
    let q := Z.subschemeι ≫ AffineSpace.map (ULift.{u} Unit) sX
    let z := AffineSpace.homOfVector (𝟙 (Spec (.of k))) (fun _ : ULift.{u} Unit => 0)
    ∃ U : B.Opens, z (IsLocalRing.closedPoint k) ∈ U ∧ IsIntegral (q ⁻¹ᵁ U).toScheme ∧
      Scheme.BirationalOver ((q ∣_ U) ≫ U.ι ≫ (B ↘ Spec (.of k))) (projToSpecCoeff k 2) := by
  intro B Z q z
  let I := ULift.{u} Unit
  let p : B ⟶ Spec (.of k) := B ↘ Spec (.of k)
  letI : IsProper (AffineSpace.map I sX) := MorphismProperty.of_isPullback (P := @IsProper)
    (AffineSpace.isPullback_map sX).flip inferInstance
  letI : IsLocallyNoetherian B := LocallyOfFiniteType.isLocallyNoetherian p
  letI : IsProper q := inferInstanceAs (IsProper (Z.subschemeι ≫ AffineSpace.map I sX))
  obtain ⟨U, hU, hflat⟩ := exists_zero_mem_open_flat_affinePencil sX D t
  letI : Nonempty U.toScheme := ⟨⟨_, hU⟩⟩
  letI : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  letI : Flat (q ∣_ U) := hflat
  letI : IsProper (q ∣_ U) := MorphismProperty.of_isPullback (P := @IsProper)
    (isPullback_morphismRestrict q U).flip inferInstance
  letI : IsLocallyNoetherian U.toScheme := LocallyOfFiniteType.isLocallyNoetherian U.ι
  letI : LocallyOfFinitePresentation (q ∣_ U) :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr IsProper.toLocallyOfFiniteType
  obtain ⟨j, hj⟩ := exists_isPullback_affinePencil_cartier sX D t
  let hp : IsPullback (e.hom ≫ j) (projToSpecCoeff k 1) q z :=
    hj.of_iso' e (.refl _) (.refl _) (.refl _) (by simp) (by simpa using he)
      (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]; rfl)
      (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]; rfl)
  obtain ⟨zU, jU, _, _, hmember⟩ := exists_isPullback_member_restrict q z
    (projToSpecCoeff k 1) (e.hom ≫ j) hp U hU
  have hbase : Scheme.BirationalOver (U.ι ≫ p) (projToSpecCoeff k 1) :=
    (U.birationalOver_of_dense p (U.2.dense ⟨_, hU⟩)).trans
      (birationalOver_affineSpace_polynomialProjectiveSpace k 1 (Equiv.ofUnique I (Fin 1)))
  exact ⟨U, hU, isIntegral_and_birationalOver_projectivePlane_of_projectiveLineFibre_rationalBase
    k (U.ι ≫ p) hbase (q ∣_ U) zU jU hmember⟩

end

end DelPezzo
