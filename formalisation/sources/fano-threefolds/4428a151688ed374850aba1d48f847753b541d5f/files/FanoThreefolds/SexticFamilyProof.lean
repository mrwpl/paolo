import FanoThreefolds.PanelBRemainingProposals
import FanoThreefolds.SexticConstructionProof
import FanoThreefolds.SexticFamilyUniversal
import FanoThreefolds.SexticFamilySmooth
import FanoThreefolds.SexticFamilyExample
import FanoThreefolds.APIWeightedSexticFamilyTarget

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial

namespace FanoThreefolds.PanelB.DegreeOne
universe u
noncomputable section

private def smoothParameters {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f]
    [LocallyOfFinitePresentation f] : Y.Opens :=
  ⟨(f '' (f.smoothLocus : Set X)ᶜ)ᶜ,
    (f.isClosedMap _ f.smoothLocus.isOpen.isClosed_compl).isOpen_compl⟩

private lemma smoothParameters_test {X Y T : Scheme.{u}} {K : Type u} [Field K]
    (f : X ⟶ Y) [IsProper f] [LocallyOfFinitePresentation f] [Flat f]
    (p : Spec (.of K) ⟶ Y) (j : T ⟶ X) (s : T ⟶ Spec (.of K))
    (sq : IsPullback j s f p) : p (IsLocalRing.closedPoint K) ∈ smoothParameters f ↔ Smooth s := by
  haveI : LocallyOfFinitePresentation s :=
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) sq inferInstance
  have loc := Scheme.Hom.smoothLocus_eq_preimage_of_isPullback sq (Or.inl (inferInstance : Flat f))
  rw [← Scheme.Hom.smoothLocus_eq_top_iff]
  constructor
  · intro h
    apply top_le_iff.mp
    intro z _
    rw [loc]
    by_contra hn
    apply h
    refine ⟨j z, hn, ?_⟩
    have eq := congrArg (fun m : T ⟶ Y => m z) sq.w
    simpa only [Scheme.Hom.comp_apply, Subsingleton.elim (s z) (IsLocalRing.closedPoint K)] using eq
  · intro h ⟨x, hx, he⟩
    obtain ⟨z,hz,_⟩ := Scheme.exists_preimage_of_isPullback sq x (IsLocalRing.closedPoint K) he
    apply hx
    rw [← hz]
    change z ∈ j ⁻¹ᵁ f.smoothLocus
    simp [← loc,h]

private theorem chart_test {X Y X' Y' T : Scheme.{u}} {K : Type u} [Field K]
    (i : Y' ⟶ Y) [IsOpenImmersion i] {j : X' ⟶ X} {f : X ⟶ Y} {g : X' ⟶ Y'}
    [IsProper g] [LocallyOfFinitePresentation g] [Flat g] (chart : IsPullback j g f i)
    (p : Spec (.of K) ⟶ Y) (m : T ⟶ X) (s : T ⟶ Spec (.of K)) (sq : IsPullback m s f p) :
    p (IsLocalRing.closedPoint K) ∈ i ''ᵁ smoothParameters g ↔
      p (IsLocalRing.closedPoint K) ∈ i.opensRange ∧ Smooth s := by
  let z := IsLocalRing.closedPoint K
  by_cases h : p z ∈ i.opensRange
  · have hr : Set.range p ⊆ Set.range i := by
      rintro _ ⟨w,rfl⟩
      exact Subsingleton.elim w z ▸ h
    let p' := IsOpenImmersion.lift i p hr
    have he : p' ≫ i = p := IsOpenImmersion.lift_fac _ _ _
    have hz : i (p' z) = p z := congrArg (fun a : Spec (.of K) ⟶ Y => a z) he
    have big : IsPullback m s f (p' ≫ i) := he ▸ sq
    have left := big.of_right' chart
    change p z ∈ _ ↔ p z ∈ _ ∧ _
    rw [and_iff_right h, ← hz, Scheme.Hom.apply_mem_image_iff]
    exact smoothParameters_test g p' _ s left
  · exact iff_of_false (fun hh => h (i.image_le_opensRange _ hh)) (fun hh => h hh.1)

private lemma axisCoeff_ne_zero {k : Type u} [Field k] {i : Fin 5} {n : ℕ}
    (h : n * sexticWeights i = 6) :
    (universalEquation k).polynomial.coeff (Finsupp.single i n) ≠ 0 := by
  obtain ⟨d, hd⟩ := exists_sexticExponent (v := Finsupp.single i n) (by
    rw [Finsupp.weight_single, nsmul_eq_mul]
    exact h)
  rw [← hd, universalEquation_coeff]
  exact X_ne_zero d

private lemma cartesian_specialization {R K : Type u} [CommRing R] [Field K]
    (W : SexticEquation R) (φ : R →+* K) :
    ∃ m : (W.map φ).model ⟶ W.model, IsPullback m (W.map φ).toSpec W.toSpec
      (Spec.map (CommRingCat.ofHom φ)) := by
  letI : Algebra R K := φ.toAlgebra
  exact W.exists_cartesian_map K

private lemma admissible_map_iff {R K : Type u} [CommRing R] [Field K]
    (W : SexticEquation R) (φ : R →+* K) :
    SexticAdmissible (W.map φ) ↔
      (φ (W.polynomial.coeff (Finsupp.single (3 : Fin 5) 3)) ≠ 0 ∧
       φ (W.polynomial.coeff (Finsupp.single (4 : Fin 5) 2)) ≠ 0) ∧ Smooth (W.map φ).toSpec := by
  change (MvPolynomial.map φ W.polynomial).coeff _ ≠ 0 ∧
    (MvPolynomial.map φ W.polynomial).coeff _ ≠ 0 ∧ Smooth (W.map φ).toSpec ↔ _
  simp only [coeff_map, and_assoc]

theorem weightedSexticParameterOpenStatement_proved : WeightedSexticParameterOpenStatement.{u} := by
  intro k _ _ _
  let R := CoefficientRing k
  let W := universalEquation k
  let a := W.polynomial.coeff (Finsupp.single (3 : Fin 5) 3)
  let b := W.polynomial.coeff (Finsupp.single (4 : Fin 5) 2)
  let S := Localization.Away (a*b)
  haveI : IsDomain S := Localization.Away.isDomain (mul_ne_zero
    (axisCoeff_ne_zero (k := k) (i := 3) (n := 3) rfl)
    (axisCoeff_ne_zero (k := k) (i := 4) (n := 2) rfl))
  let G := W.map (algebraMap R S)
  let i := Spec.map (CommRingCat.ofHom (algebraMap R S))
  haveI : IsOpenImmersion i := inferInstanceAs (IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (a*b))))))
  obtain ⟨j, chart⟩ := W.exists_cartesian_map S
  haveI : Flat G.toSpec := flat_of_unit_last G (by
    change IsUnit ((MvPolynomial.map _ W.polynomial).coeff _)
    rw [coeff_map]
    exact IsLocalization.Away.isUnit_of_dvd (a*b) (dvd_mul_left b a))
  haveI : IsProper G.toSpec := G.isProper_toSpec
  haveI : Algebra.FinitePresentation S G.coordinateRing := Algebra.FinitePresentation.quotient (Submodule.fg_span_singleton _)
  haveI : AlgebraicGeometry.FinitePresentation G.toSpec := Proj.finitePresentation_toSpecZero_comp_algebraMap G.grading
  let U := i ''ᵁ smoothParameters G.toSpec
  have test (c : SexticExponent → k) :
      Spec.map (CommRingCat.ofHom (aeval c).toRingHom) (IsLocalRing.closedPoint k) ∈ U ↔
        SexticAdmissible (W.map (aeval c).toRingHom) := by
    let φ : R →+* k := (aeval c).toRingHom
    obtain ⟨m, sq⟩ := cartesian_specialization W φ
    let p := Spec.map (CommRingCat.ofHom φ)
    have hc : p (IsLocalRing.closedPoint k) ∈ i.opensRange ↔ φ a ≠ 0 ∧ φ b ≠ 0 := by
      change PrimeSpectrum.comap φ (IsLocalRing.closedPoint k) ∈
        Set.range (PrimeSpectrum.comap (algebraMap R S)) ↔ _
      rw [PrimeSpectrum.localization_away_comap_range S (a*b)]
      change φ (a*b) ∉ IsLocalRing.maximalIdeal k ↔ _
      rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot, map_mul]
      exact mul_ne_zero_iff
    change p _ ∈ U ↔ SexticAdmissible (W.map φ)
    exact (chart_test i chart p m (W.map φ).toSpec sq).trans
      ((and_congr hc Iff.rfl).trans (admissible_map_iff W φ).symm)
  let c := fun d => (fermatSextic k).polynomial.coeff (sexticExponentVector d)
  have hf : W.map (aeval c).toRingHom = fermatSextic k := universalEquation_specializes _
  have hc := (test c).2 (hf ▸ fermatSextic_admissible k)
  refine ⟨W, rfl, U, ⟨⟨_, hc⟩⟩, ?_, ⟨c,hc⟩, test, fun c ha => suppliedWeightedSexticStatement_proved k _ ha⟩
  intro t ht
  let p := (CoefficientSpace k).fromSpecResidueField t
  have sq : IsPullback (W.toSpec.fiberι t) (W.toSpec.fiberToSpecResidueField t) W.toSpec p := IsPullback.of_hasPullback _ _
  let z := IsLocalRing.closedPoint ((CoefficientSpace k).residueField t)
  have hz : p z = t := Scheme.fromSpecResidueField_apply (X := CoefficientSpace k) t z
  have hmem : p z ∈ U := hz.symm ▸ ht
  exact ((chart_test i chart p _ _ sq).1 hmem).2

end
end FanoThreefolds.PanelB.DegreeOne
