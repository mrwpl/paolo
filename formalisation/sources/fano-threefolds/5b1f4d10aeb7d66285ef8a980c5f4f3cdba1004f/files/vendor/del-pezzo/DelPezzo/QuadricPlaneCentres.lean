import DelPezzo.QuadricToPlaneProposal
import DelPezzo.QuadricCoordinates
import StacksFrontier.AlgebraicGeometry.Blowup.AffinePointBlowup
import StacksFrontier.AlgebraicGeometry.Blowup.CartierCentre
import StacksFrontier.AlgebraicGeometry.Blowup.TwoStepTower
import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Smooth
import StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.IdealSheafComap
import StacksFrontier.AlgebraicGeometry.TwoGeneratorSquare
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.RingTheory.MvPolynomial.Ideal

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading X_mem_one)
open HomogeneousLocalization MvPolynomial

universe u

namespace DelPezzo.QuadricPlane

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The reduced union of distinct closed points has the product of their two ideals. -/
theorem pairIdeal_eq_mul {Y : Scheme.{u}} (a b : Y)
    (ha : IsClosed ({a} : Set Y)) (hb : IsClosed ({b} : Set Y)) (hab : a ≠ b) :
    quadricPairIdeal a b ha hb = quadricPointIdeal a ha * quadricPointIdeal b hb := by
  let I := quadricPointIdeal a ha
  let J := quadricPointIdeal b hb
  have hs : I ⊔ J = ⊤ := by
    apply (Scheme.IdealSheafData.support_eq_bot_iff _).mp
    rw [Scheme.IdealSheafData.support_sup]
    apply SetLike.coe_injective
    change (I.support : Set Y) ∩ (J.support : Set Y) = ∅
    simp only [I, J, quadricPointIdeal, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_singleton.mpr hab)
  refine (Scheme.IdealSheafData.vanishingIdeal_sup
    (⟨{a}, ha⟩ : Closeds Y) (⟨{b}, hb⟩ : Closeds Y)).trans ?_
  apply Scheme.IdealSheafData.ext
  funext U
  exact (Ideal.mul_eq_inf_of_coprime
    (show I.ideal U ⊔ J.ideal U = ⊤ from congrArg (fun K : Y.IdealSheafData => K.ideal U) hs)).symm

/-- Restriction away from the support gives the unit ideal. -/
theorem comap_eq_top_of_avoids {Y X : Scheme.{u}} (I : Y.IdealSheafData) (j : X ⟶ Y)
    (h : ∀ z : X, j z ∉ I.support) : I.comap j = ⊤ := by
  apply (Scheme.IdealSheafData.support_eq_bot_iff _).mp
  rw [Scheme.IdealSheafData.support_comap]
  ext z
  exact ⟨fun hz => (h z hz).elim, False.elim⟩

/-- An open chart off the centre lifts isomorphically onto its full inverse image. -/
theorem exists_open_away {Y X : Scheme.{u}} (I : Y.IdealSheafData) (j : X ⟶ Y)
    [IsOpenImmersion j] (h : ∀ z : X, j z ∉ I.support) :
    ∃ w : X ⟶ blowUp I, IsOpenImmersion w ∧ w ≫ blowUpToBase I = j ∧
      Set.range w.base = blowUpToBase I ⁻¹' Set.range j.base := by
  let J := I.comap j
  have hJ : Stacks.Divisors.IsEffectiveCartierDivisor J := by
    rw [show J = ⊤ from comap_eq_top_of_avoids I j h]
    exact Stacks.Divisors.isEffectiveCartierDivisor_top
  letI : IsIso (blowUpToBase J) := Stacks.Blowup.isIso_blowUpToBase_of_isEffectiveCartierDivisor J hJ
  obtain ⟨v, hv, hw, hr⟩ := exists_isOpenImmersion_blowUp_comap I j
  letI : IsOpenImmersion v := hv
  refine ⟨inv (blowUpToBase J) ≫ v, inferInstance, ?_, ?_⟩
  · rw [Category.assoc, ← hw, IsIso.inv_hom_id_assoc]
  · simp only [Scheme.Hom.comp_base, TopCat.hom_comp, ContinuousMap.coe_comp, Set.range_comp,
      (surjective_base_of_isIso (inv (blowUpToBase J))).range_eq, Set.image_univ, hr]

/-- On the first chart of a disjoint pair, only its first point contributes to the ideal. -/
theorem pairIdeal_comap_of_avoids_second {Y X : Scheme.{u}} (a b : Y)
    (ha : IsClosed ({a} : Set Y)) (hb : IsClosed ({b} : Set Y)) (hab : a ≠ b)
    (j : X ⟶ Y) [IsOpenImmersion j] (h : ∀ z : X, j z ≠ b) :
    (quadricPairIdeal a b ha hb).comap j = (quadricPointIdeal a ha).comap j := by
  have htop := comap_eq_top_of_avoids (quadricPointIdeal b hb) j (fun z => by
    change j z ∉ ((quadricPointIdeal b hb).support : Set Y)
    rw [quadricPointIdeal, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    change j z ≠ b
    exact h z)
  rw [pairIdeal_eq_mul a b ha hb hab,
    Scheme.IdealSheafData.comap_mul_of_isOpenImmersion, htop, ← Scheme.IdealSheafData.one_eq_top,
    mul_one]

/-- The canonical ordered strict transforms of disjoint points give the same blowup over Y. -/
noncomputable def twoPointTowerIso {Y : Scheme.{u}} (a b : Y)
    (ha : IsClosed ({a} : Set Y)) (hb : IsClosed ({b} : Set Y)) (hab : a ≠ b) :
    Over.mk (TwoStepTower.strictTower (quadricPointIdeal a ha) (quadricPointIdeal b hb)) ≅
      Over.mk (blowUpToBase (quadricPairIdeal a b ha hb)) := by
  rw [pairIdeal_eq_mul a b ha hb hab]
  apply TwoStepTower.strictTowerMulIso
  change Disjoint ((quadricPointIdeal a ha).support : Set Y) ((quadricPointIdeal b hb).support : Set Y)
  simp only [quadricPointIdeal, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  change Disjoint ({a} : Set Y) {b}
  exact Set.disjoint_singleton.mpr hab

section Origin
variable (k : Type u) [Field k]

/-- The maximal ideal of the coordinate origin, with its actual `Spec` point. -/
noncomputable def origin : Spec (.of (MvPolynomial (Fin 2) k)) :=
  ⟨RingHom.ker constantCoeff, RingHom.ker_isPrime (constantCoeff : MvPolynomial (Fin 2) k →+* k)⟩

theorem origin_closed : IsClosed ({origin k} : Set (Spec (.of (MvPolynomial (Fin 2) k)))) :=
  (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2
    (RingHom.ker_isMaximal_of_surjective constantCoeff (fun a : k => ⟨C a, by simp⟩))

theorem origin_asIdeal : (origin k).asIdeal = Ideal.span {(X 0 : MvPolynomial (Fin 2) k), X 1} := by
  have hr : Set.range (X : Fin 2 → MvPolynomial (Fin 2) k) = {X 0, X 1} := by
    ext f
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  rw [← hr]
  change RingHom.ker constantCoeff = MvPolynomial.idealOfVars (Fin 2) k
  ext f
  change constantCoeff f = 0 ↔ _
  rw [← pow_one (MvPolynomial.idealOfVars (Fin 2) k), MvPolynomial.mem_pow_idealOfVars_iff']
  constructor
  · intro h x hx
    have he : Finsupp.degree x = 0 := by omega
    rw [Finsupp.degree_eq_zero_iff] at he
    simpa [he, MvPolynomial.constantCoeff] using h
  · intro h
    simpa [MvPolynomial.constantCoeff] using h 0 (by simp)

/-- The reduced point ideal is the native two-generator blowup centre in these variables. -/
theorem originIdeal_eq : quadricPointIdeal (origin k) (origin_closed k) =
    Stacks.AlmostBlowUp.centerIdealSheaf (MvPolynomial (Fin 2) k) (X 0) (X 1) := by
  unfold quadricPointIdeal Stacks.AlmostBlowUp.centerIdealSheaf Stacks.AlmostBlowUp.centerIdeal
  exact (vanishingIdeal_singleton_eq_ofIdealTop
    (A := CommRingCat.of (MvPolynomial (Fin 2) k)) (origin k) (origin_closed k)).trans
    (congrArg (fun I : Ideal (MvPolynomial (Fin 2) k) =>
      Scheme.IdealSheafData.ofIdealTop (X := Spec (.of (MvPolynomial (Fin 2) k)))
        (Ideal.map (Scheme.ΓSpecIso (.of (MvPolynomial (Fin 2) k))).inv.hom I)) (origin_asIdeal k))

/-- Any open immersion of the affine plane taking its origin to the marked closed point
identifies the actual inverse-image ideal with the native two-generator centre. -/
theorem pointIdeal_comap_chartOrigin {Y : Scheme.{u}} (j : Spec (.of (MvPolynomial (Fin 2) k)) ⟶ Y)
    [IsOpenImmersion j] (hq : IsClosed ({j (origin k)} : Set Y)) :
    (quadricPointIdeal (j (origin k)) hq).comap j =
      Stacks.AlmostBlowUp.centerIdealSheaf (MvPolynomial (Fin 2) k) (X 0) (X 1) :=
  (pointIdeal_comap_isOpenImmersion j (origin k) (origin_closed k) hq).trans (originIdeal_eq k)
end Origin

/-- A homogeneous coordinate is nonzero at an affine tuple exactly on the ordinary
distinguished open of that entry. -/
theorem point_preimage_basicOpen (k : Type u) [CommRing k] {n : ℕ} {B : Type u}
    [CommRing B] [Algebra k B] (z : Fin (n+1) → B) (i : Fin (n+1)) (hi : IsUnit (z i))
    (j : Fin (n+1)) :
    QuadricCoordinates.point k z i hi ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen (polyGrading k n) (X j) =
      PrimeSpectrum.basicOpen (z j) := by
  let φ := MvPolynomial.eval₂Hom (algebraMap k B) z
  have hu : IsUnit (φ (X i)) := by simpa [φ] using hi
  change (Spec.map (CommRingCat.ofHom (Stacks.ProjPoint.awayEval (polyGrading k n) φ (X i) hu)) ≫
    AlgebraicGeometry.Proj.awayι (polyGrading k n) (X i) (X_mem_one k n i) Nat.one_pos) ⁻¹ᵁ
      AlgebraicGeometry.Proj.basicOpen (polyGrading k n) (X j) = PrimeSpectrum.basicOpen (z j)
  rw [Scheme.Hom.comp_preimage, AlgebraicGeometry.Proj.awayι_preimage_basicOpen
    (𝒜 := polyGrading k n) (X_mem_one k n i) Nat.one_pos (X_mem_one k n j) Nat.one_pos]
  change PrimeSpectrum.basicOpen (Stacks.ProjPoint.awayEval (polyGrading k n) φ (X i) hu
    (Away.isLocalizationElem (X_mem_one k n i) (X_mem_one k n j))) = _
  simp only [Away.isLocalizationElem, Stacks.ProjPoint.awayEval_mk, φ, pow_one,
    MvPolynomial.eval₂Hom_X']
  ext p
  exact not_congr (p.asIdeal.mul_unit_mem_iff_mem (Units.isUnit _))

/-- Pointwise form of the distinguished-open computation on any affine source. -/
theorem point_mem_basicOpen (k : Type u) [CommRing k] {n : ℕ} {B : Type u}
    [CommRing B] [Algebra k B] (z : Fin (n+1) → B) (i : Fin (n+1)) (hi : IsUnit (z i))
    (p : Spec (.of B)) (j : Fin (n+1)) :
    QuadricCoordinates.point k z i hi p ∈ AlgebraicGeometry.Proj.basicOpen (polyGrading k n) (X j) ↔
      z j ∉ p.asIdeal :=
  SetLike.ext_iff.mp (point_preimage_basicOpen k z i hi j) p

section Plane
variable (k : Type u) [Field k]

/-- The standard affine plane chart, with variables in the order complementary to i. -/
noncomputable abbrev planeChart (i : Fin 3) := QuadricCoordinates.chart k 2 i

/-- The two specified plane centres are the origins of the A and B charts. -/
noncomputable def centre (i : Fin 2) : AlgebraicGeometry.Proj (polyGrading k 2) :=
  planeChart k i.castSucc (origin k)

theorem specMap_constantCoeff_closedPoint :
    (Spec.map (CommRingCat.ofHom (constantCoeff : MvPolynomial (Fin 2) k →+* k)))
      (IsLocalRing.closedPoint k) = origin k := by
  apply PrimeSpectrum.ext
  change Ideal.comap constantCoeff (IsLocalRing.maximalIdeal k) = RingHom.ker _
  rw [IsLocalRing.maximalIdeal_eq_bot]
  rfl

theorem centre_closed [IsAlgClosed k] (i : Fin 2) : IsClosed ({centre k i} : Set _) := by
  let g := Spec.map (CommRingCat.ofHom (constantCoeff : MvPolynomial (Fin 2) k →+* k))
  let σ := g ≫ planeChart k i.castSucc
  let p := Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff k 2
  letI : Smooth p := Stacks.AlgebraicGeometry.ProjPolyChart.smooth_projToSpecCoeff k 2
  have hs : σ ≫ p = 𝟙 _ := by
    change (g ≫ QuadricCoordinates.chart k 2 i.castSucc) ≫ _ = _
    rw [Category.assoc, QuadricCoordinates.chart_toBase]
    change Spec.map _ ≫ Spec.map _ = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
      show (constantCoeff : MvPolynomial (Fin 2) k →+* k).comp (algebraMap k _) = RingHom.id k by
        ext t; simp [MvPolynomial.algebraMap_eq]]
    exact Spec.map_id _
  have h := ((pointEquivClosedPoint p) ⟨σ, hs⟩).2
  change IsClosed ({planeChart k i.castSucc (g (IsLocalRing.closedPoint k))} : Set _) at h
  simpa only [g, specMap_constantCoeff_closedPoint, centre] using h

/-- Each labelled centre belongs to just one of the three standard charts. -/
theorem centre_mem_chart_iff (i : Fin 2) (j : Fin 3) :
    centre k i ∈ (planeChart k j).opensRange ↔ j = i.castSucc := by
  rw [QuadricCoordinates.chart_opensRange]
  change QuadricCoordinates.point k (QuadricCoordinates.chartTuple k 2 i.castSucc)
    i.castSucc (by simp) (origin k) ∈ AlgebraicGeometry.Proj.basicOpen (polyGrading k 2) (X j) ↔ j = i.castSucc
  rw [point_mem_basicOpen]
  change constantCoeff (QuadricCoordinates.chartTuple k 2 i.castSucc j) ≠ 0 ↔ j = i.castSucc
  by_cases h : j = i.castSucc
  · subst j
    simp
  · obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq h
    simp [h]

theorem centres_ne : centre k 0 ≠ centre k 1 := by
  intro e
  have h := (centre_mem_chart_iff k 0 0).2 rfl
  rw [e] at h
  exact (by decide : (0 : Fin 3) ≠ (1 : Fin 2).castSucc) ((centre_mem_chart_iff k 1 0).1 h)

end Plane

end DelPezzo.QuadricPlane
