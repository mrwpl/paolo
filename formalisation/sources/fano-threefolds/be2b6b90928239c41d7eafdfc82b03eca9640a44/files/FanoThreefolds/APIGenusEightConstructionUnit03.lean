import FanoThreefolds.APIGenusEightConstructionUnit02
import FanoThreefolds.PanelBPluckerMap

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open Stacks.SectionsToProjectiveSpace
open Stacks.AlgebraicGeometry.RelativeProjChain (polyGradedHom)
universe u
namespace FanoThreefolds.PanelE.API20261208.GenusEight.Frame
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local implicit_reducible] AlgebraicGeometry.projectiveSpaceAtUniverse Grassmannian.chartCover

noncomputable abbrev large := Grassmannian.pluckerDim 4 6
abbrev Grading := FanoThreefolds.PanelB.Plucker.Grading.{u}

noncomputable def signedVariable (R : Type u) [CommRing R] (t : Fin (large + 1)) : MvPolynomial (Fin 15) R :=
  (nativeCoordEquiv.symm t).elim (fun j => X j) (fun j => -X j)

noncomputable def compression (R : Type u) [CommRing R] : Grading R large →+*ᵍ Grading R 14 :=
  polyGradedHom (Grading R 14) (fun r => isHomogeneous_C (Fin 15) r) (signedVariable R) fun t => by
    unfold signedVariable
    cases nativeCoordEquiv.symm t with
    | inl j => exact isHomogeneous_X R j
    | inr j => exact (isHomogeneous_X R j).neg

theorem compression_surjective (R : Type u) [CommRing R] : Function.Surjective (compression R) := by
  let lift : MvPolynomial (Fin 15) R →ₐ[R] MvPolynomial (Fin (large + 1)) R :=
    aeval (fun j => X (nativeCoordEquiv (Sum.inl j)))
  have retraction : (aeval (signedVariable R)).comp lift = AlgHom.id R (MvPolynomial (Fin 15) R) := by
    ext i; simp [lift, signedVariable]
  exact fun p => ⟨lift p, AlgHom.congr_fun retraction p⟩

noncomputable def signedEmbedding (R : Type u) [CommRing R] :
    AlgebraicGeometry.Proj (Grading R 14) ⟶ AlgebraicGeometry.Proj (Grading R large) :=
  Proj.map (compression R) (Proj.irrelevant_le_map_of_surjective _ (compression_surjective R))

instance (R : Type u) [CommRing R] : IsClosedImmersion (signedEmbedding R) :=
  Proj.isClosedImmersion_map_of_surjective' _ (compression_surjective R)

noncomputable abbrev Chart (ι : Column) : Scheme.{u} :=
  Spec (.of (MvPolynomial (Grassmannian.ChartIndex.{u} (k := 4) (n := 6) ι) (ULift.{u} ℤ)))

noncomputable def sections {T : Scheme.{u}} (ι : Column) (g : T ⟶ Chart ι) : Fin 15 → Γ(T, ⊤) :=
  fun i => Grassmannian.pluckerSections (k := 4) (n := 6) ι g (nativeCoordEquiv (Sum.inl i))

theorem sections_at {T : Scheme.{u}} (c : Column) (g : T ⟶ Chart c) (i : Fin 15) :
    sections c g i = matrixMinors (Grassmannian.chartMatrix (k := 4) (n := 6) c (AffineSpace.toSpecMvPolyIntEquiv _ g)) i := by
  change Grassmannian.plucker _ ((Grassmannian.pluckerIndexEquiv 4 6).symm
    ((Grassmannian.pluckerIndexEquiv 4 6) (plus i))) = _
  exact congrArg (Grassmannian.plucker _) (Equiv.symm_apply_apply (Grassmannian.pluckerIndexEquiv 4 6) (plus i))

theorem sections_negative {T : Scheme.{u}} (ι : Column) (g : T ⟶ Chart ι) (i : Fin 15) :
    Grassmannian.pluckerSections (k := 4) (n := 6) ι g (nativeCoordEquiv (Sum.inr i)) = -sections ι g i := by
  have em : signedColumnEquiv (Sum.inr i) = minus i := rfl
  rw [sections_at]; simp only [Grassmannian.pluckerSections, nativeCoordEquiv, Equiv.trans_apply, Equiv.symm_apply_apply, em]
  exact minus_minor _ i

theorem span_sections {T : Scheme.{u}} (ι : Column) (g : T ⟶ Chart ι) : Ideal.span (Set.range (sections ι g)) = ⊤ := by
  apply top_unique
  rw [← Grassmannian.span_pluckerSections (k := 4) (n := 6) ι g, Ideal.span_le]
  rintro _ ⟨t, rfl⟩
  obtain ⟨z, rfl⟩ := nativeCoordEquiv.surjective t
  cases z with
  | inl i => exact Ideal.subset_span ⟨i,rfl⟩
  | inr i => rw [sections_negative]; exact (Ideal.span (Set.range (sections ι g))).neg_mem (Ideal.subset_span ⟨i,rfl⟩)

theorem signedSections_triangle {T : Scheme.{u}}
    (s : Fin 15 → Γ(T, ⊤)) (t : Fin (large + 1) → Γ(T, ⊤))
    (hs : Ideal.span (Set.range s) = ⊤) (ht : Ideal.span (Set.range t) = ⊤)
    (hplus : ∀ i, t (nativeCoordEquiv (Sum.inl i)) = s i)
    (hminus : ∀ i, t (nativeCoordEquiv (Sum.inr i)) = -s i) :
    toProjectiveSpaceAtUniverse s hs ≫ signedEmbedding (ULift.{u} ℤ) = toProjectiveSpaceAtUniverse t ht := by
  let φ := compression (ULift.{u} ℤ)
  have ev : (sectionsHom s).comp φ.toRingHom = sectionsHom t := by
    apply MvPolynomial.ringHom_ext
    · intro v
      change sectionsHom s (aeval (signedVariable _) (C v)) = sectionsHom t (C v)
      simp [sectionsHom]
    · intro l
      obtain ⟨z,rfl⟩ := nativeCoordEquiv.surjective l
      change sectionsHom s (aeval (signedVariable _) (X (nativeCoordEquiv z))) = sectionsHom t (X (nativeCoordEquiv z))
      cases z with
      | inl i => simp [signedVariable, hplus]
      | inr i => simp [signedVariable, hminus]
  have hirr : (HomogeneousIdeal.irrelevant (coordGrading.{u} large)).toIdeal.map ((sectionsHom s).comp φ.toRingHom) = ⊤ := by
    rw [ev]; exact map_irrelevant_eq_top t ht
  exact (Proj.fromOfGlobalSections_comp_map φ (Proj.irrelevant_le_map_of_surjective _ (compression_surjective _))
    (sectionsHom s) (map_irrelevant_eq_top s hs) hirr).trans (by simp only [toProjectiveSpaceAtUniverse, ev])

noncomputable def chartMap (c : Column) : Chart.{u} c ⟶ projectiveSpaceAtUniverse.{u} 14 :=
  toProjectiveSpaceAtUniverse (sections c (𝟙 _)) (span_sections c (𝟙 _))

theorem chartMap_signed (c : Column) : chartMap c ≫ signedEmbedding (ULift.{u} ℤ) = Grassmannian.chartPluckerMap (k := 4) (n := 6) c :=
  signedSections_triangle _ _ _ _ (fun _ => rfl) (sections_negative c (𝟙 _))

noncomputable def fourteen : Grassmannian.scheme.{u} 4 6 ⟶ projectiveSpaceAtUniverse.{u} 14 :=
  (Grassmannian.chartCover 4 6).glueMorphisms chartMap fun ι κ => by
    let a := pullback.fst (Grassmannian.chart 4 6 ι) (Grassmannian.chart 4 6 κ)
    let b := pullback.snd (Grassmannian.chart 4 6 ι) (Grassmannian.chart 4 6 κ)
    let j := signedEmbedding (ULift.{u} ℤ)
    apply (cancel_mono j).mp
    change (a ≫ chartMap ι) ≫ j = (b ≫ chartMap κ) ≫ j
    exact (Category.assoc a (chartMap ι) j).trans ((congrArg (a ≫ ·) (chartMap_signed ι)).trans
      ((Grassmannian.chartPluckerMap_compat (k := 4) (n := 6) a b pullback.condition).trans
        (((congrArg (b ≫ ·) (chartMap_signed κ)).symm).trans (Category.assoc b (chartMap κ) j).symm)))

@[reassoc] theorem chart_comp_fourteen (ι : Column) : Grassmannian.chart 4 6 ι ≫ fourteen.{u} = chartMap ι :=
  (Grassmannian.chartCover 4 6).ι_glueMorphisms _ _ ι

theorem fourteen_signed : fourteen.{u} ≫ signedEmbedding (ULift.{u} ℤ) = Grassmannian.pluckerMap 4 6 := by
  apply (Grassmannian.chartCover 4 6).hom_ext
  change ∀ ι : Column, Grassmannian.chart 4 6 ι ≫ fourteen ≫ _ = _
  intro ι
  exact (Category.assoc (Grassmannian.chart 4 6 ι) fourteen (signedEmbedding (ULift.{u} ℤ))).symm.trans
    ((congrArg (· ≫ signedEmbedding (ULift.{u} ℤ)) (chart_comp_fourteen ι)).trans
      ((chartMap_signed ι).trans (Grassmannian.chart_comp_pluckerMap 4 6 ι).symm))

instance : IsClosedImmersion fourteen.{u} := by
  letI : IsClosedImmersion (signedEmbedding (ULift.{u} ℤ)) := Proj.isClosedImmersion_map_of_surjective' _ (compression_surjective _)
  haveI : IsClosedImmersion (fourteen.{u} ≫ signedEmbedding (ULift.{u} ℤ)) := by
    rw [fourteen_signed]; exact Grassmannian.isClosedImmersion_pluckerMap.{u} 4 6
  exact IsClosedImmersion.of_comp_isClosedImmersion fourteen (signedEmbedding (ULift.{u} ℤ))

theorem comp_chartMap {T : Scheme.{u}} (c : Column) (g : T ⟶ Chart c) :
    g ≫ chartMap c = toProjectiveSpaceAtUniverse (sections c g) (span_sections c g) := by
  apply (cancel_mono (signedEmbedding (ULift.{u} ℤ))).mp
  exact (Category.assoc g (chartMap c) _).trans
    ((congrArg (g ≫ ·) (chartMap_signed c)).trans
      ((Grassmannian.comp_chartPluckerMap (k := 4) (n := 6) c g).trans
        (signedSections_triangle (sections c g) _ _ _ (fun _ => rfl) (sections_negative c g)).symm))

end FanoThreefolds.PanelE.API20261208.GenusEight.Frame
