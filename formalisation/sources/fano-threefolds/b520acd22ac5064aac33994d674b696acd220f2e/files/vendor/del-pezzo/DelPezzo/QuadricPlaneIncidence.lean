import DelPezzo.QuadricPlaneCentres
import DelPezzo.QuadricAffineCharts

open CategoryTheory AlgebraicGeometry TopologicalSpace
open MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)

universe u

namespace DelPezzo.QuadricPlane

attribute [local instance] MvPolynomial.gradedAlgebra

variable (k : Type u) [Field k] [IsAlgClosed k]

/-- The actual reduced two-point centre on the polynomial projective plane. -/
noncomputable abbrev ideal := quadricPairIdeal (centre k 0) (centre k 1) (centre_closed k 0) (centre_closed k 1)

/-- The plane side of the incidence surface. -/
noncomputable abbrev W := blowUp (ideal k)

noncomputable abbrev toPlane := blowUpToBase (ideal k)

theorem pairIdeal_comm {Y : Scheme.{u}} (a b : Y)
    (ha : IsClosed ({a} : Set Y)) (hb : IsClosed ({b} : Set Y)) :
    quadricPairIdeal a b ha hb = quadricPairIdeal b a hb ha :=
  congrArg Scheme.IdealSheafData.vanishingIdeal
    (SetLike.coe_injective (Set.union_comm ({a} : Set Y) {b}))

theorem chart_avoids_centre (j : Fin 3) (i : Fin 2) (h : j ≠ i.castSucc)
    (z : Spec (.of (QuadricAffine.R k))) : planeChart k j z ≠ centre k i := by
  intro e
  have hz : planeChart k j z ∈ (planeChart k j).opensRange := ⟨z, rfl⟩
  rw [e] at hz
  exact h ((centre_mem_chart_iff k i j).mp hz)

/-- The inverse image of the reduced pair in each of its two coordinate charts is
the actual ideal sheaf of the affine coordinate origin. -/
theorem ideal_comap_chart (i : Fin 2) :
    (ideal k).comap (planeChart k i.castSucc) = QuadricAffine.center k := by
  have aux (a b : Fin 2) (hab : centre k a ≠ centre k b) (hj : a.castSucc ≠ b.castSucc) :
      (quadricPairIdeal (centre k a) (centre k b) (centre_closed k a) (centre_closed k b)).comap
        (planeChart k a.castSucc) = QuadricAffine.center k :=
    (pairIdeal_comap_of_avoids_second _ _ _ _ hab (planeChart k a.castSucc)
      (chart_avoids_centre k a.castSucc b hj)).trans
        (pointIdeal_comap_chartOrigin k (planeChart k a.castSucc) (centre_closed k a))
  fin_cases i
  · exact aux 0 1 (centres_ne k) (by decide)
  · change (quadricPairIdeal (centre k 0) (centre k 1) _ _).comap _ = _
    rw [pairIdeal_comm (centre k 0) (centre k 1)]
    exact aux 1 0 (centres_ne k).symm (by decide)

/-- A base chart identifying the centre with J embeds the entire blowup in J
as the inverse image of that base chart, compatibly with both projections. -/
theorem exists_open_of_comap_eq {Y X : Scheme.{u}} (I : Y.IdealSheafData) (j : X ⟶ Y)
    [IsOpenImmersion j] (J : X.IdealSheafData) (h : I.comap j = J) :
    ∃ v : blowUp J ⟶ blowUp I, IsOpenImmersion v ∧
      v ≫ blowUpToBase I = blowUpToBase J ≫ j ∧
      Set.range v.base = blowUpToBase I ⁻¹' Set.range j.base := by
  subst J
  obtain ⟨v, hv, hw, hr⟩ := exists_isOpenImmersion_blowUp_comap I j
  exact ⟨v, hv, hw.symm, hr⟩

private theorem exists_overChart (i : Fin 2) :
    ∃ v : blowUp (QuadricAffine.center k) ⟶ W k, IsOpenImmersion v ∧
      v ≫ toPlane k = blowUpToBase (QuadricAffine.center k) ≫ planeChart k i.castSucc ∧
      Set.range v.base = toPlane k ⁻¹' Set.range (planeChart k i.castSucc).base :=
  exists_open_of_comap_eq (ideal k) (planeChart k i.castSucc) _ (ideal_comap_chart k i)

/-- The A or B chart before resolving its two determinant charts. -/
noncomputable def overChart (i : Fin 2) : blowUp (QuadricAffine.center k) ⟶ W k :=
  (exists_overChart k i).choose

instance (i : Fin 2) : IsOpenImmersion (overChart k i) := (exists_overChart k i).choose_spec.1

@[reassoc] theorem overChart_toPlane (i : Fin 2) :
    overChart k i ≫ toPlane k = blowUpToBase (QuadricAffine.center k) ≫ planeChart k i.castSucc :=
  (exists_overChart k i).choose_spec.2.1

theorem overChart_range (i : Fin 2) :
    Set.range (overChart k i).base = toPlane k ⁻¹' Set.range (planeChart k i.castSucc).base :=
  (exists_overChart k i).choose_spec.2.2

/-- A determinant chart over A or B, with its affine polynomial coordinates. -/
noncomputable def chart (i h : Fin 2) : Spec (.of (QuadricAffine.R k)) ⟶ W k :=
  QuadricAffine.chart k h ≫ overChart k i

instance (i h : Fin 2) : IsOpenImmersion (chart k i h) := by
  unfold chart
  infer_instance

@[reassoc] theorem chart_toPlane (i h : Fin 2) :
    chart k i h ≫ toPlane k =
      QuadricAffine.chart k h ≫ blowUpToBase (QuadricAffine.center k) ≫ planeChart k i.castSucc := by
  rw [chart, Category.assoc, overChart_toPlane]

private theorem chartC_exists :
    ∃ w : Spec (.of (QuadricAffine.R k)) ⟶ W k, IsOpenImmersion w ∧
      w ≫ toPlane k = planeChart k 2 ∧ Set.range w.base = toPlane k ⁻¹' Set.range (planeChart k 2).base := by
  apply exists_open_away
  intro z
  change planeChart k 2 z ∉ ((ideal k).support : Set _)
  simp only [ideal, quadricPairIdeal, Scheme.IdealSheafData.coe_support_vanishingIdeal,
    Set.mem_union, Set.mem_singleton_iff]
  exact not_or_intro (chart_avoids_centre k 2 0 (by decide) z) (chart_avoids_centre k 2 1 (by decide) z)

/-- Over the C-chart neither centre is present, so the chart is the original affine plane. -/
noncomputable def chartC : Spec (.of (QuadricAffine.R k)) ⟶ W k := (chartC_exists k).choose

instance : IsOpenImmersion (chartC k) := (chartC_exists k).choose_spec.1

@[reassoc] theorem chartC_toPlane : chartC k ≫ toPlane k = planeChart k 2 :=
  (chartC_exists k).choose_spec.2.1

theorem chartC_range : Set.range (chartC k).base = toPlane k ⁻¹' Set.range (planeChart k 2).base :=
  (chartC_exists k).choose_spec.2.2

/-- The two determinant charts over A, the two over B, and the ordinary C-chart cover W. -/
theorem chart_cover (z : W k) :
    (∃ i h : Fin 2, z ∈ Set.range (chart k i h)) ∨ z ∈ Set.range (chartC k) := by
  have hcov := Stacks.AlgebraicGeometry.ProjPolyChart.iSup_basicOpen_X_eq_top k 2
  have hmem : toPlane k z ∈ (⨆ j : Fin 3, AlgebraicGeometry.Proj.basicOpen (polyGrading k 2) (X j)) :=
    hcov.ge trivial
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hmem
  rw [← QuadricCoordinates.chart_opensRange] at hj
  have hAB (i : Fin 2) (h : toPlane k z ∈ (planeChart k i.castSucc).opensRange) :
      ∃ d : Fin 2, z ∈ Set.range (chart k i d) := by
    have hz : z ∈ Set.range (overChart k i).base := (overChart_range k i).symm.subset h
    obtain ⟨x, rfl⟩ := hz
    obtain ⟨d, y, rfl⟩ := QuadricAffine.charts_cover k x
    exact ⟨d, y, rfl⟩
  fin_cases j
  · exact Or.inl ⟨0, hAB 0 hj⟩
  · exact Or.inl ⟨1, hAB 1 hj⟩
  · exact Or.inr ((chartC_range k).symm.subset hj)

omit [IsAlgClosed k] in
/-- At an arbitrary affine source prime, equality with a coordinate centre means that
the two complementary coordinates vanish in its residue field. -/
theorem point_apply_eq_centre_iff {B : Type u} [CommRing B] [Algebra k B]
    (z : Fin 3 → B) (i : Fin 3) (hi : IsUnit (z i)) (p : Spec (.of B)) (a : Fin 2) :
    QuadricCoordinates.point k z i hi p = centre k a ↔
      ∀ j : Fin 3, j ≠ a.castSucc → z j ∈ p.asIdeal := by
  classical
  let y := QuadricCoordinates.point k z i hi p
  have mem (j : Fin 3) : y ∈ (planeChart k j).opensRange ↔ z j ∉ p.asIdeal := by
    rw [QuadricCoordinates.chart_opensRange]
    exact point_mem_basicOpen k z i hi p j
  constructor
  · intro e j hj
    by_contra hn
    have hm := (mem j).mpr hn
    change y = centre k a at e
    exact hj ((centre_mem_chart_iff k a j).mp (e ▸ hm))
  · intro h
    have hcov := Stacks.AlgebraicGeometry.ProjPolyChart.iSup_basicOpen_X_eq_top k 2
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (show y ∈ (⨆ j : Fin 3,
        AlgebraicGeometry.Proj.basicOpen (polyGrading k 2) (X j)) from hcov.ge trivial)
    rw [← QuadricCoordinates.chart_opensRange] at hj
    have hja : j = a.castSucc := by
      by_contra hne
      exact (mem j).mp hj (h j hne)
    subst j
    obtain ⟨t, ht⟩ := hj
    have hX (m : Fin 2) : (X m : MvPolynomial (Fin 2) k) ∈ t.asIdeal := by
      let v := a.castSucc.succAbove m
      have hnot : y ∉ (planeChart k v).opensRange := fun hm =>
        (mem v).mp hm (h v (a.castSucc.succAbove_ne m))
      rw [← ht, QuadricCoordinates.chart_opensRange] at hnot
      by_contra hf
      apply hnot
      apply (point_mem_basicOpen k (QuadricCoordinates.chartTuple k 2 a.castSucc) a.castSucc
        (by simp) t v).mpr
      simpa only [v, QuadricCoordinates.chartTuple_succAbove] using hf
    have hle : (origin k).asIdeal ≤ t.asIdeal := by
      rw [origin_asIdeal, Ideal.span_le]
      rintro f (rfl | rfl)
      · exact hX 0
      · exact hX 1
    have hmax := (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mp (origin_closed k)
    have heq : t = origin k := PrimeSpectrum.ext (hmax.eq_of_le t.isPrime.ne_top hle).symm
    exact ht.symm.trans (congrArg (fun r => planeChart k a.castSucc r) heq)

/-- The labelled point [1:0] of the projective line. -/
noncomputable def lineOrigin : AlgebraicGeometry.Proj (polyGrading k 1) :=
  QuadricCoordinates.point k (![1, 0] : Fin 2 → k) 0 (by simp) (IsLocalRing.closedPoint k)

omit [IsAlgClosed k] in
/-- Equality of an arbitrary affine-valued projective-line point with [1:0] at a
scheme point is vanishing of its second coordinate at that prime. -/
theorem point_apply_eq_lineOrigin_iff {B : Type u} [CommRing B] [Algebra k B]
    (z : Fin 2 → B) (i : Fin 2) (hi : IsUnit (z i)) (p : Spec (.of B)) :
    QuadricCoordinates.point k z i hi p = lineOrigin k ↔ z 1 ∈ p.asIdeal := by
  classical
  let v : Fin 2 → k := ![1, 0]
  have hv : IsUnit (v 0) := by simp [v]
  let U := AlgebraicGeometry.Proj.basicOpen (polyGrading k 1) (X 1)
  have hn : lineOrigin k ∉ U := by
    intro h
    exact (point_mem_basicOpen k v 0 hv (IsLocalRing.closedPoint k) 1).mp h
      (IsLocalRing.closedPoint k).asIdeal.zero_mem
  constructor
  · intro e
    by_contra h
    apply hn
    rw [← e]
    exact (point_mem_basicOpen k z i hi p 1).mpr h
  · intro hz
    have hi0 : i = 0 := by
      fin_cases i
      · rfl
      · exact (p.isPrime.ne_top (p.asIdeal.eq_top_of_isUnit_mem hz hi)).elim
    subst i
    let D := B ⧸ p.asIdeal
    letI : IsDomain D := (Ideal.Quotient.isDomain_iff_prime p.asIdeal).2 p.isPrime
    let c : B →ₐ[k] D := Ideal.Quotient.mkₐ k p.asIdeal
    let δ : k →ₐ[k] D := Algebra.ofId k D
    let q : Spec (.of D) := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum D)
    have hq : Spec.map (CommRingCat.ofHom c.toRingHom) q = p := by
      apply PrimeSpectrum.ext
      exact Ideal.mk_ker
    have hu : IsUnit (c (z 0)) := hi.map c
    have hs : IsUnit (δ (v 0)) := hv.map δ
    have hzero : c (z 1) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hz
    have hw (j : Fin 2) : c (z j) = (hu.unit : D) * δ (v j) := by
      fin_cases j <;> simp [v, hu.unit_spec, hzero]
    have hδ : Spec.map (CommRingCat.ofHom δ.toRingHom) ≫ QuadricCoordinates.point k v 0 hv =
        QuadricCoordinates.point k (fun j => c (z j)) 0 hu :=
      (QuadricCoordinates.specMap_point k δ v 0 hv).trans
        (QuadricCoordinates.point_scale k _ _ 0 0 hs hu hu.unit hw)
    calc
      QuadricCoordinates.point k z 0 hi p =
          (Spec.map (CommRingCat.ofHom c.toRingHom) ≫ QuadricCoordinates.point k z 0 hi) q := by
        rw [Scheme.Hom.comp_apply, hq]
      _ = (Spec.map (CommRingCat.ofHom δ.toRingHom) ≫ QuadricCoordinates.point k v 0 hv) q := by
        rw [QuadricCoordinates.specMap_point, hδ]
      _ = lineOrigin k := congrArg (fun t => QuadricCoordinates.point k v 0 hv t)
        (Subsingleton.elim _ (IsLocalRing.closedPoint k))

omit [IsAlgClosed k] in
/-- The affine coordinate origin of the first chart represents the marked point [1:0]. -/
theorem chart_origin_eq_lineOrigin :
    QuadricCoordinates.chart k 1 0
      (⟨RingHom.ker (constantCoeff : MvPolynomial (Fin 1) k →+* k), RingHom.ker_isPrime _⟩ :
        Spec (.of (MvPolynomial (Fin 1) k))) = lineOrigin k := by
  apply (point_apply_eq_lineOrigin_iff k _ 0 _ _).mpr
  change constantCoeff (QuadricCoordinates.chartTuple k 1 0 1) = 0
  change constantCoeff (QuadricCoordinates.chartTuple k 1 0 ((0 : Fin 2).succAbove 0)) = 0
  rw [QuadricCoordinates.chartTuple_succAbove, constantCoeff_X]

omit [IsAlgClosed k] in
theorem lineOrigin_mem_chart_iff (j : Fin 2) :
    lineOrigin k ∈ (QuadricCoordinates.chart k 1 j).opensRange ↔ j = 0 := by
  rw [QuadricCoordinates.chart_opensRange]
  refine (point_mem_basicOpen k (![1,0] : Fin 2 → k) 0 (by simp) (IsLocalRing.closedPoint k) j).trans ?_
  fin_cases j <;> simp [IsLocalRing.closedPoint, IsLocalRing.maximalIdeal_eq_bot]

/-- Every point of the C-chart lies outside the support of the reduced pair. -/
theorem planeChartC_avoids_support (z : Spec (.of (QuadricAffine.R k))) :
    planeChart k 2 z ∉ (ideal k).support := by
  change planeChart k 2 z ∉ ((ideal k).support : Set _)
  rw [ideal, quadricPairIdeal, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  exact not_or_intro (chart_avoids_centre k 2 0 (by decide) z) (chart_avoids_centre k 2 1 (by decide) z)

theorem toPlane_chartC_avoids (z : Spec (.of (QuadricAffine.R k))) :
    toPlane k (chartC k z) ∉ (ideal k).support := by
  rw [← Scheme.Hom.comp_apply, chartC_toPlane]
  exact planeChartC_avoids_support k z

/-- The C-chart contains an origin, so the centre of the plane blowup is a nonzero ideal sheaf. -/
theorem ideal_ne_bot : ideal k ≠ ⊥ := by
  intro h
  apply planeChartC_avoids_support k (origin k)
  rw [h, Scheme.IdealSheafData.support_bot]
  trivial

end DelPezzo.QuadricPlane
