import DelPezzo.QuadricAffineBlowup
import DelPezzo.QuadricCoordinates
import StacksFrontier.AlgebraicGeometry.Blowup.TwoGeneratorConditions
import StacksFrontier.AlgebraicGeometry.Constructions.ProjPointOfRingHom

open CategoryTheory AlgebraicGeometry MvPolynomial HomogeneousLocalization
open Stacks.AlgebraicGeometry.ProjPolyChart
open Stacks.AlmostBlowUp
open Stacks.ProjectiveCohomology (polyGradedMap irrelevant_le_map_polyGradedMap projModelMap)

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace DelPezzo.QuadricAffine

noncomputable section

variable (k : Type u) [CommRing k]

abbrev coord (i : Fin 2) := modificationCoord (R k) (X 0) (X 1) i

private theorem coord_mem (i : Fin 2) : coord k i ∈ grading k 1 :=
  modificationCoord_mem (R k) (X 0) (X 1) i

abbrev chartRing (i : Fin 2) := Away (grading k) (coord k i)

/-- In the i-th chart the i-th variable is the pivot; the other variable is the slope. -/
def substitution (i : Fin 2) : R k →+* R k :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun j => if j = i then X i else X i * X j)

@[simp] theorem substitution_C (i : Fin 2) (a : k) :
    substitution k i (C a) = C a := MvPolynomial.eval₂Hom_C _ _ _

@[simp] theorem substitution_X (i j : Fin 2) :
    substitution k i (X j) = if j = i then X i else X i * X j := MvPolynomial.eval₂Hom_X' _ _ _

/-- Homogeneous coordinates of the projective direction on this chart. -/
def directionVector (i j : Fin 2) : R k := if j = i then 1 else X j

private def modelEval (i : Fin 2) : modificationRing (R k) (X 0) (X 1) →+* R k :=
  Ideal.Quotient.lift _ (MvPolynomial.eval₂Hom (substitution k i) (directionVector k i)) (by
    have h : relationIdeal (R k) (X 0) (X 1) ≤ RingHom.ker
        (MvPolynomial.eval₂Hom (substitution k i) (directionVector k i)) := by
      rw [relationIdeal, Ideal.span_le]
      rintro y (rfl : y = _)
      apply RingHom.mem_ker.mpr
      fin_cases i <;> simp [directionVector, mul_comm]
    exact fun _ hp => RingHom.mem_ker.mp (h hp))

private theorem modelEval_mk (i : Fin 2) (p : MvPolynomial (Fin 2) (R k)) :
    modelEval k i (Ideal.Quotient.mk _ p) =
      MvPolynomial.eval₂Hom (substitution k i) (directionVector k i) p := rfl

private theorem modelEval_coord (i j : Fin 2) :
    modelEval k i (coord k j) = directionVector k i j :=
  (modelEval_mk k i (X j)).trans (MvPolynomial.eval₂Hom_X' _ _ _)

private theorem coordUnit (i : Fin 2) : IsUnit (modelEval k i (coord k i)) := by
  rw [modelEval_coord]
  simp [directionVector]

private def chartEval (i : Fin 2) : chartRing k i →+* R k :=
  Stacks.ProjPoint.awayEval (grading k) (modelEval k i) (coord k i) (coordUnit k i)

private abbrev fromBase (i : Fin 2) := chartAwayMap (R k) (X 0) (X 1) i

private abbrev ratio (i j : Fin 2) := chartDiv (R k) (X 0) (X 1) i j

private theorem ratio_eq_mk (i j : Fin 2) : ratio k i j =
    Away.mk (grading k) (coord_mem k i) 1 (coord k j) (by simpa using coord_mem k j) := by
  apply HomogeneousLocalization.val_injective
  unfold ratio chartDiv
  rw [HomogeneousLocalization.val_mk, Away.val_mk]
  congr 1
  exact Subtype.ext (pow_one _).symm

private theorem chartEval_fromBase (i : Fin 2) (a : R k) :
    chartEval k i (fromBase k i a) = substitution k i a :=
  (Stacks.ProjPoint.awayEval_fromZeroRingHom (grading k) (modelEval k i) (coord k i)
    (coord_mem k i) (coordUnit k i) (baseRingHom (R k) (X 0) (X 1) a)).trans
    ((modelEval_mk k i (C a)).trans (MvPolynomial.eval₂Hom_C _ _ _))

private theorem chartEval_ratio (i j : Fin 2) :
    chartEval k i (ratio k i j) = directionVector k i j := by
  have hu : (coordUnit k i).unit = 1 := by
    apply Units.ext
    simp [IsUnit.unit_spec, modelEval_coord, directionVector]
  rw [ratio_eq_mk, chartEval, Stacks.ProjPoint.awayEval_mk, hu, modelEval_coord]
  simp

private theorem fromBase_other (i j : Fin 2) (h : j ≠ i) :
    fromBase k i (X j) = fromBase k i (X i) * ratio k i j := by
  fin_cases i <;> fin_cases j
  · exact (h rfl).elim
  · exact chartAwayMap_zero_f₂ (R k) (X 0) (X 1)
  · exact chartAwayMap_one_f₁ (R k) (X 0) (X 1)
  · exact (h rfl).elim

private def fromPoly (i : Fin 2) : R k →+* chartRing k i :=
  MvPolynomial.eval₂Hom ((fromBase k i).comp C)
    (fun j => if j = i then fromBase k i (X i) else ratio k i j)

private theorem fromPoly_C (i : Fin 2) (a : k) :
    fromPoly k i (C a) = fromBase k i (C a) := MvPolynomial.eval₂Hom_C _ _ _

private theorem fromPoly_X (i j : Fin 2) :
    fromPoly k i (X j) = if j = i then fromBase k i (X i) else ratio k i j :=
  MvPolynomial.eval₂Hom_X' _ _ _

private theorem fromPoly_substitution (i : Fin 2) (a : R k) :
    fromPoly k i (substitution k i a) = fromBase k i a := by
  apply RingHom.congr_fun (f := (fromPoly k i).comp (substitution k i)) (g := fromBase k i) _ a
  apply MvPolynomial.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, substitution_C, fromPoly_C]
  · intro j
    by_cases h : j = i
    · subst j
      simp [fromPoly_X]
    · simpa [h, fromPoly_X] using (fromBase_other k i j h).symm

private theorem eval_fromPoly (i : Fin 2) (a : R k) :
    chartEval k i (fromPoly k i a) = a := by
  apply RingHom.congr_fun (f := (chartEval k i).comp (fromPoly k i)) (g := RingHom.id _) _ a
  apply MvPolynomial.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, fromPoly_C, chartEval_fromBase, substitution_C, RingHom.id_apply]
  · intro j
    by_cases h : j = i
    · subst j
      simp [fromPoly_X, chartEval_fromBase]
    · simp [fromPoly_X, h, chartEval_ratio, directionVector]

private abbrev ambientMap (i : Fin 2) :=
  Away.map (quotientGraded k) (X i)

private theorem ambientMap_surjective (i : Fin 2) : Function.Surjective (ambientMap k i) := by
  intro z
  obtain ⟨n, c, hc, rfl⟩ := Away.mk_surjective (grading k) (coord_mem k i) z
  obtain ⟨P, hP, hPc⟩ := AddSubgroup.mem_map.mp hc
  refine ⟨Away.mk (polyGrading (R k) 1) (X_mem_one (R k) 1 i) n P
    ((Submodule.mem_toAddSubgroup _).mp hP), ?_⟩
  rw [ambientMap, Away.map_mk]
  subst c
  rfl

private def generators (i : Fin 2) :
    MvPolynomial {j : Fin 2 // j ≠ i} (R k) →+* chartRing k i :=
  (ambientMap k i).comp (chartHom (R k) 1 i)

private theorem generators_C (i : Fin 2) (a : R k) :
    generators k i (C a) = fromBase k i a := by
  refine (congrArg (ambientMap k i)
    ((chartHom_C (R k) 1 i a).trans (coeffToAway_eq_mk (R k) 1 i a))).trans ?_
  refine (Away.map_mk (quotientGraded k) (X i) (X_mem_one (R k) 1 i) 0 (C a)
    (C_mem_zero (R k) 1 a)).trans ?_
  apply HomogeneousLocalization.val_injective
  rw [Away.val_mk]
  refine Eq.trans ?_ (chartAwayMap_val (R k) (X 0) (X 1) i a).symm
  exact congrArg (Localization.mk ((quotientGraded k) (C a))) (Subtype.ext (pow_zero _))

private theorem generators_X (i : Fin 2) (j : {j : Fin 2 // j ≠ i}) :
    generators k i (X j) = ratio k i j.val := by
  refine (congrArg (ambientMap k i) (chartHom_X (R k) 1 i j)).trans ?_
  refine (Away.map_mk (quotientGraded k) (X i) (X_mem_one (R k) 1 i) 1 (X j.val)
    (X_mem_smul (R k) 1 j.val)).trans ?_
  exact (ratio_eq_mk k i j.val).symm

private theorem fromPoly_eval (i : Fin 2) (a : chartRing k i) :
    fromPoly k i (chartEval k i a) = a := by
  have onto : Function.Surjective (generators k i) :=
    (ambientMap_surjective k i).comp (chartHom_surjective (R k) 1 i)
  obtain ⟨p, rfl⟩ := onto a
  apply RingHom.congr_fun (f := ((fromPoly k i).comp (chartEval k i)).comp (generators k i))
    (g := generators k i) _ p
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, generators_C, chartEval_fromBase, fromPoly_substitution]
  · intro j
    simp only [RingHom.comp_apply, generators_X, chartEval_ratio, directionVector, if_neg j.2,
      fromPoly_X]

/-- The standard determinant chart is the full affine plane over k, including its exceptional line. -/
def chartRingEquiv (i : Fin 2) : chartRing k i ≃+* R k := by
  have hl : Function.LeftInverse (fromPoly k i) (chartEval k i) := fromPoly_eval k i
  have hr : Function.RightInverse (fromPoly k i) (chartEval k i) := eval_fromPoly k i
  exact RingEquiv.ofBijective (chartEval k i) ⟨hl.injective, hr.surjective⟩

theorem chartRingEquiv_base (i : Fin 2) (a : R k) :
    chartRingEquiv k i (chartAwayMap (R k) (X 0) (X 1) i a) = substitution k i a :=
  chartEval_fromBase k i a

theorem chartRingEquiv_slope (i j : Fin 2) :
    chartRingEquiv k i (chartDiv (R k) (X 0) (X 1) i j) = directionVector k i j :=
  chartEval_ratio k i j

/-- The two standard affine-plane maps into the ideal-sheaf blowup. -/
def chart (i : Fin 2) : Spec (.of (R k)) ⟶ blowUp (center k) :=
  Spec.map (CommRingCat.ofHom (chartEval k i)) ≫ awayChartι (R k) (X 0) (X 1) i ≫ (blowupIsoModel k).inv

private instance (i : Fin 2) : IsIso (CommRingCat.ofHom (chartEval k i)) :=
  (ConcreteCategory.isIso_iff_bijective _).2 (chartRingEquiv k i).bijective

instance (i : Fin 2) : IsOpenImmersion (chart k i) := by
  unfold chart
  infer_instance

@[reassoc] theorem chart_toBase (i : Fin 2) :
    chart k i ≫ blowUpToBase (center k) = Spec.map (CommRingCat.ofHom (substitution k i)) := by
  rw [chart, Category.assoc, Category.assoc, blowupIsoModel_inv_toBase, awayι_comp_modificationToBase,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun f : R k →+* R k => Spec.map (CommRingCat.ofHom f))
    (RingHom.ext (chartEval_fromBase k i))

/-- Both affine chart inclusions jointly cover the intrinsic blowup. -/
theorem charts_cover (x : blowUp (center k)) : ∃ i y, chart k i y = x := by
  let z := (blowupIsoModel k).hom x
  have hx : z ∈ ⨆ i : Fin 2, Proj.basicOpen (grading k) (coord k i) := by
    rw [iSup_basicOpen_modificationCoord_eq_top]
    exact Set.mem_univ _
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  rw [← Proj.opensRange_awayι (grading k) (coord k i) (coord_mem k i) Nat.one_pos] at hi
  obtain ⟨s, hs⟩ := hi
  obtain ⟨y, hy⟩ := (Spec.map (CommRingCat.ofHom (chartEval k i))).surjective s
  refine ⟨i, y, ?_⟩
  change (blowupIsoModel k).inv (awayChartι (R k) (X 0) (X 1) i
    (Spec.map (CommRingCat.ofHom (chartEval k i)) y)) = x
  rw [hy]
  refine (congrArg (fun t => (blowupIsoModel k).inv t) hs).trans ?_
  change (blowupIsoModel k).inv ((blowupIsoModel k).hom x) = x
  rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id] <;> rfl

theorem exists_mem_chart (x : blowUp (center k)) : ∃ i : Fin 2, x ∈ Set.range (chart k i) :=
  charts_cover k x

/-- The direction maps are [1:t] and [r:1], including at the exceptional points of both charts. -/
@[reassoc] theorem chart_direction (i : Fin 2) :
    chart k i ≫ direction k =
      QuadricCoordinates.point k (directionVector k i) i (by simp [directionVector]) := by
  let f := (quotientGraded k).comp (polyGradedMap (Fin 2) (algebraMap k (R k)))
  have hf : HomogeneousIdeal.irrelevant (grading k) ≤ (HomogeneousIdeal.irrelevant (polyGrading k 1)).map f :=
    HomogeneousIdeal.irrelevant_le_map_comp (irrelevant_le_map_polyGradedMap (Fin 2) (algebraMap k (R k)))
      (Proj.irrelevant_le_map_of_surjective _ (quotientGraded_surjective k))
  have hmodel : modelDirection k = Proj.map f hf := by
    unfold modelDirection modelEmbedding projModelMap
    rw [← Proj.map_comp]
  have hX (j : Fin 2) : f (X j) = coord k j := by
    change Ideal.Quotient.mk _ (MvPolynomial.map (algebraMap k (R k)) (X j)) = _
    rw [MvPolynomial.map_X] <;> rfl
  have hu : IsUnit (modelEval k i (f (X i))) := (hX i).symm ▸ coordUnit k i
  have he : (modelEval k i).comp (f : MvPolynomial (Fin 2) k →+* _) =
      MvPolynomial.eval₂Hom (algebraMap k (R k)) (directionVector k i) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change modelEval k i (Ideal.Quotient.mk _ (MvPolynomial.map (algebraMap k (R k)) (C a))) = _
      rw [MvPolynomial.map_C, modelEval_mk, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C]
      exact substitution_C k i a
    · intro j
      change modelEval k i (f (X j)) = _
      rw [hX, modelEval_coord, MvPolynomial.eval₂Hom_X']
  have hpoint : chart k i ≫ direction k = Stacks.ProjPoint.point (grading k) (modelEval k i)
      (coord k i) (coord_mem k i) Nat.one_pos (coordUnit k i) ≫ modelDirection k := by
    simp only [chart, direction, Category.assoc, Iso.inv_hom_id_assoc] <;> rfl
  rw [hpoint, hmodel]
  calc
    _ = Stacks.ProjPoint.point (grading k) (modelEval k i) (f (X i))
          (f.2 (X_mem_one k 1 i)) Nat.one_pos hu ≫ Proj.map f hf :=
      congrArg (· ≫ Proj.map f hf) (Stacks.ProjPoint.point_congr _ _ (hX i).symm _ _ _ _ _)
    _ = Stacks.ProjPoint.point (polyGrading k 1) ((modelEval k i).comp (f : _ →+* _))
          (X i) (X_mem_one k 1 i) Nat.one_pos hu :=
      Stacks.ProjPoint.point_comp_map _ f hf (modelEval k i) (X i) (X_mem_one k 1 i) Nat.one_pos hu
    _ = _ := Stacks.ProjPoint.point_congr_ringHom _ he _ _ _ _ _

end

end DelPezzo.QuadricAffine
