import DelPezzo.QuadricProductPoint
import DelPezzo.QuadricMarkedCoordinates

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial TopologicalSpace

universe u

namespace DelPezzo.QuadricMarked

noncomputable section

variable (k : Type u) [Field k] [IsAlgClosed k]

abbrev centreIdeal := quadricPointIdeal (QuadricProduct.markedPoint k) (QuadricProduct.markedPoint_closed k)
abbrev Z := blowUp (centreIdeal k)
abbrev π := blowUpToBase (centreIdeal k)

private theorem centralExists :
    ∃ j : blowUp (QuadricAffine.center k) ⟶ Z k, IsOpenImmersion j ∧
      j ≫ π k = blowUpToBase (QuadricAffine.center k) ≫ QuadricProduct.chart k 0 0 ∧
      Set.range j = π k ⁻¹' Set.range (QuadricProduct.chart k 0 0) :=
  QuadricPlane.exists_open_of_comap_eq _ _ _
    (QuadricPlane.pointIdeal_comap_chartOrigin k _ (QuadricProduct.markedPoint_closed k))

def central := (centralExists k).choose
instance : IsOpenImmersion (central k) := (centralExists k).choose_spec.1

@[reassoc] theorem central_toBase :
    central k ≫ π k = blowUpToBase (QuadricAffine.center k) ≫ QuadricProduct.chart k 0 0 :=
  (centralExists k).choose_spec.2.1

theorem central_range : Set.range (central k) = π k ⁻¹' Set.range (QuadricProduct.chart k 0 0) :=
  (centralExists k).choose_spec.2.2

private theorem awayExists (i j : Fin 2) (h : ¬ (i = 0 ∧ j = 0)) :
    ∃ v : QuadricProduct.plane k ⟶ Z k, IsOpenImmersion v ∧
      v ≫ π k = QuadricProduct.chart k i j ∧ Set.range v = π k ⁻¹' Set.range (QuadricProduct.chart k i j) := by
  apply QuadricPlane.exists_open_away
  intro z hz
  have he : QuadricProduct.chart k i j z = QuadricProduct.markedPoint k := by
    change QuadricProduct.chart k i j z ∈ ((centreIdeal k).support : Set _) at hz
    rw [centreIdeal, quadricPointIdeal, Scheme.IdealSheafData.coe_support_vanishingIdeal] at hz
    exact hz
  exact h ((QuadricProduct.markedPoint_mem_chart k i j).mp ⟨z, he⟩)

def away (i j : Fin 2) (h : ¬ (i = 0 ∧ j = 0)) := (awayExists k i j h).choose
instance (i j : Fin 2) (h) : IsOpenImmersion (away k i j h) := (awayExists k i j h).choose_spec.1
@[reassoc] theorem away_toBase (i j : Fin 2) (h) : away k i j h ≫ π k = QuadricProduct.chart k i j :=
  (awayExists k i j h).choose_spec.2.1
theorem away_range (i j : Fin 2) (h) :
    Set.range (away k i j h) = π k ⁻¹' Set.range (QuadricProduct.chart k i j) :=
  (awayExists k i j h).choose_spec.2.2

def sourceChart : Fin 5 → (QuadricProduct.plane k ⟶ Z k) :=
  ![QuadricAffine.chart k 0 ≫ central k, QuadricAffine.chart k 1 ≫ central k,
    away k 0 1 (by decide), away k 1 0 (by decide), away k 1 1 (by decide)]

instance (i : Fin 5) : IsOpenImmersion (sourceChart k i) := by
  fin_cases i <;> dsimp [sourceChart] <;> infer_instance

theorem sourceChart_cover (z : Z k) : ∃ i : Fin 5, z ∈ Set.range (sourceChart k i) := by
  obtain ⟨i, j, hz⟩ := QuadricProduct.chart_cover k (π k z)
  have hc (hc : π k z ∈ Set.range (QuadricProduct.chart k 0 0)) :
      ∃ i : Fin 5, z ∈ Set.range (sourceChart k i) := by
    obtain ⟨z', rfl⟩ := (central_range k).symm.subset hc
    obtain ⟨d, x, rfl⟩ := QuadricAffine.charts_cover k z'
    fin_cases d
    · exact ⟨0,x,rfl⟩
    · exact ⟨1,x,rfl⟩
  fin_cases i <;> fin_cases j
  · exact hc hz
  · exact ⟨2, (away_range k 0 1 (by decide)).symm.subset hz⟩
  · exact ⟨3, (away_range k 1 0 (by decide)).symm.subset hz⟩
  · exact ⟨4, (away_range k 1 1 (by decide)).symm.subset hz⟩

private def swapAlg : QuadricAffine.R k ≃ₐ[k] QuadricAffine.R k :=
  MvPolynomial.renameEquiv k (Equiv.swap (0 : Fin 2) 1)

private def swap : QuadricProduct.plane k ⟶ QuadricProduct.plane k :=
  Spec.map (CommRingCat.ofHom (swapAlg k).toRingEquiv.toRingHom)

private instance : IsIso (swap k) := by
  letI : IsIso (CommRingCat.ofHom (swapAlg k).toRingEquiv.toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (swapAlg k).bijective
  unfold swap
  infer_instance

/-- Corresponding affine charts on the plane blowup. On the B-pivot and the A-side chart
with the second direction nonzero the order of the affine coordinates is exchanged. -/
def targetChart : Fin 5 → (QuadricProduct.plane k ⟶ QuadricPlane.W k) :=
  ![swap k ≫ QuadricPlane.chart k 1 0, QuadricPlane.chart k 0 0,
    swap k ≫ QuadricPlane.chart k 0 1, QuadricPlane.chart k 1 1, QuadricPlane.chartC k]

instance (i : Fin 5) : IsOpenImmersion (targetChart k i) := by
  fin_cases i <;> dsimp [targetChart] <;> infer_instance

omit [IsAlgClosed k] in
private theorem range_swap_comp {X : Scheme.{u}} (f : QuadricProduct.plane k ⟶ X) :
    Set.range (swap k ≫ f) = Set.range f := by
  change Set.range (f ∘ swap k) = _
  have hsurj : Function.Surjective (swap k) := (swap k).homeomorph.surjective
  rw [Set.range_comp, hsurj.range_eq, Set.image_univ]

theorem targetChart_cover (w : QuadricPlane.W k) : ∃ i : Fin 5, w ∈ Set.range (targetChart k i) := by
  obtain ⟨a, b, h⟩ | h := QuadricPlane.chart_cover k w
  · fin_cases a <;> fin_cases b
    · exact ⟨1, h⟩
    · exact ⟨2, (range_swap_comp k _).symm.subset h⟩
    · exact ⟨0, (range_swap_comp k _).symm.subset h⟩
    · exact ⟨3, h⟩
  · exact ⟨4, h⟩

private def subAlg (i : Fin 2) : QuadricAffine.R k →ₐ[k] QuadricAffine.R k :=
  { QuadricAffine.substitution k i with commutes' := fun a => QuadricAffine.substitution_C k i a }

omit [IsAlgClosed k] in
private theorem point_congr {B : Type u} [CommRing B] [Algebra k B] {n : ℕ}
    {a b : Fin (n+1) → B} {i j : Fin (n+1)} {hi : IsUnit (a i)} {hj : IsUnit (b j)}
    (h : ∀ l, a l = b l) : QuadricCoordinates.point k a i hi = QuadricCoordinates.point k b j hj := by
  obtain rfl := funext h
  exact QuadricCoordinates.point_pivot _ _ _ _ _ _

omit [IsAlgClosed k] in
private theorem sub_point {n : ℕ} (i : Fin 2) (a : Fin (n+1) → QuadricAffine.R k) (l) (hl) :
    Spec.map (CommRingCat.ofHom (QuadricAffine.substitution k i)) ≫ QuadricCoordinates.point k a l hl =
      QuadricCoordinates.point k (fun j => QuadricAffine.substitution k i (a j)) l (hl.map _) :=
  QuadricCoordinates.specMap_point k (subAlg k i) a l hl

omit [IsAlgClosed k] in
private theorem variable_point (i j : Fin 2) :
    QuadricProduct.coordinateProjection k i ≫ QuadricCoordinates.chart k 1 j =
      QuadricCoordinates.point k (fun l => QuadricProduct.variableMap k i
        (QuadricCoordinates.chartTuple k 1 j l)) j (by simp) :=
  QuadricCoordinates.specMap_point k (QuadricProduct.variableMap k i) _ _ _

omit [IsAlgClosed k] in
private theorem swap_point {n : ℕ} (a : Fin (n+1) → QuadricAffine.R k) (l) (hl) :
    swap k ≫ QuadricCoordinates.point k a l hl =
      QuadricCoordinates.point k (fun j => swapAlg k (a j)) l (hl.map _) :=
  QuadricCoordinates.specMap_point k (swapAlg k).toAlgHom a l hl

open QuadricMarkedCoordinates

omit [IsAlgClosed k] in
private theorem tuple10 : QuadricCoordinates.chartTuple k 1 0 = ![1, X 0] := by
  funext l
  fin_cases l <;> first | exact QuadricCoordinates.chartTuple_self k 1 0
                        | exact QuadricCoordinates.chartTuple_succAbove k 1 0 0

omit [IsAlgClosed k] in
private theorem tuple11 : QuadricCoordinates.chartTuple k 1 1 = ![X 0, 1] := by
  funext l
  fin_cases l <;> first | exact QuadricCoordinates.chartTuple_self k 1 1
                        | exact QuadricCoordinates.chartTuple_succAbove k 1 1 0

omit [IsAlgClosed k] in
private theorem tuple20 : QuadricCoordinates.chartTuple k 2 0 = ![1, X 0, X 1] := by
  funext l
  fin_cases l <;> first | exact QuadricCoordinates.chartTuple_self k 2 0
                        | exact QuadricCoordinates.chartTuple_succAbove k 2 0 0
                        | exact QuadricCoordinates.chartTuple_succAbove k 2 0 1

omit [IsAlgClosed k] in
private theorem tuple21 : QuadricCoordinates.chartTuple k 2 1 = ![X 0, 1, X 1] := by
  funext l
  fin_cases l <;> first | exact QuadricCoordinates.chartTuple_self k 2 1
                        | exact QuadricCoordinates.chartTuple_succAbove k 2 1 0
                        | exact QuadricCoordinates.chartTuple_succAbove k 2 1 1

omit [IsAlgClosed k] in
private theorem tuple22 : QuadricCoordinates.chartTuple k 2 2 = ![X 0, X 1, 1] := by
  funext l
  fin_cases l <;> first | exact QuadricCoordinates.chartTuple_self k 2 2
                        | exact QuadricCoordinates.chartTuple_succAbove k 2 2 0
                        | exact QuadricCoordinates.chartTuple_succAbove k 2 2 1

theorem sourceChart_fst (i : Fin 5) : sourceChart k i ≫ π k ≫ pullback.fst _ _ = xMap k i := by
  fin_cases i
  · change (QuadricAffine.chart k 0 ≫ central k) ≫ π k ≫ pullback.fst _ _ = xMap k 0
    rw [Category.assoc, central_toBase_assoc, QuadricProduct.chart_fst,
      QuadricAffine.chart_toBase_assoc, variable_point, sub_point]
    apply point_congr k
    intro l
    fin_cases l <;> simp [xTuple, tuple10, QuadricProduct.variableMap, mul_comm]
  · change (QuadricAffine.chart k 1 ≫ central k) ≫ π k ≫ pullback.fst _ _ = xMap k 1
    rw [Category.assoc, central_toBase_assoc, QuadricProduct.chart_fst,
      QuadricAffine.chart_toBase_assoc, variable_point, sub_point]
    apply point_congr k
    intro l
    fin_cases l <;> simp [xTuple, tuple10, QuadricProduct.variableMap, mul_comm]
  · change away k 0 1 (by decide) ≫ π k ≫ pullback.fst _ _ = xMap k 2
    rw [away_toBase_assoc, QuadricProduct.chart_fst, variable_point]
    apply point_congr k
    intro l
    fin_cases l <;> simp [xTuple, tuple10, QuadricProduct.variableMap, mul_comm]
  · change away k 1 0 (by decide) ≫ π k ≫ pullback.fst _ _ = xMap k 3
    rw [away_toBase_assoc, QuadricProduct.chart_fst, variable_point]
    apply point_congr k
    intro l
    fin_cases l <;> simp [xTuple, tuple11, QuadricProduct.variableMap, mul_comm]
  · change away k 1 1 (by decide) ≫ π k ≫ pullback.fst _ _ = xMap k 4
    rw [away_toBase_assoc, QuadricProduct.chart_fst, variable_point]
    apply point_congr k
    intro l
    fin_cases l <;> simp [xTuple, tuple11, QuadricProduct.variableMap, mul_comm]

theorem sourceChart_snd (i : Fin 5) : sourceChart k i ≫ π k ≫ pullback.snd _ _ = yMap k i := by
  fin_cases i
  · change (QuadricAffine.chart k 0 ≫ central k) ≫ π k ≫ pullback.snd _ _ = yMap k 0
    rw [Category.assoc, central_toBase_assoc, QuadricProduct.chart_snd,
      QuadricAffine.chart_toBase_assoc, variable_point, sub_point]
    apply point_congr k
    intro l
    fin_cases l <;> simp [yTuple, tuple10, QuadricProduct.variableMap]
  · change (QuadricAffine.chart k 1 ≫ central k) ≫ π k ≫ pullback.snd _ _ = yMap k 1
    rw [Category.assoc, central_toBase_assoc, QuadricProduct.chart_snd,
      QuadricAffine.chart_toBase_assoc, variable_point, sub_point]
    apply point_congr k
    intro l
    fin_cases l <;> simp [yTuple, tuple10, QuadricProduct.variableMap]
  · change away k 0 1 (by decide) ≫ π k ≫ pullback.snd _ _ = yMap k 2
    rw [away_toBase_assoc, QuadricProduct.chart_snd, variable_point]
    apply point_congr k
    intro l
    fin_cases l <;> simp [yTuple, tuple11, QuadricProduct.variableMap]
  · change away k 1 0 (by decide) ≫ π k ≫ pullback.snd _ _ = yMap k 3
    rw [away_toBase_assoc, QuadricProduct.chart_snd, variable_point]
    apply point_congr k
    intro l
    fin_cases l <;> simp [yTuple, tuple10, QuadricProduct.variableMap]
  · change away k 1 1 (by decide) ≫ π k ≫ pullback.snd _ _ = yMap k 4
    rw [away_toBase_assoc, QuadricProduct.chart_snd, variable_point]
    apply point_congr k
    intro l
    fin_cases l <;> simp [yTuple, tuple11, QuadricProduct.variableMap]

theorem targetChart_toPlane (i : Fin 5) : targetChart k i ≫ QuadricPlane.toPlane k = planeMap k i := by
  fin_cases i
  · change (swap k ≫ QuadricPlane.chart k 1 0) ≫ QuadricPlane.toPlane k = planeMap k 0
    rw [Category.assoc, QuadricPlane.chart_toPlane, QuadricAffine.chart_toBase_assoc, QuadricPlane.planeChart, QuadricCoordinates.chart, sub_point, swap_point]
    apply point_congr k
    intro l
    fin_cases l <;> simp [planeTuple, tuple21, swapAlg, mul_comm]
  · change QuadricPlane.chart k 0 0 ≫ QuadricPlane.toPlane k = planeMap k 1
    rw [QuadricPlane.chart_toPlane, QuadricAffine.chart_toBase_assoc, QuadricPlane.planeChart, QuadricCoordinates.chart, sub_point]
    apply point_congr k
    intro l
    fin_cases l <;> simp [planeTuple, tuple20, mul_comm]
  · change (swap k ≫ QuadricPlane.chart k 0 1) ≫ QuadricPlane.toPlane k = planeMap k 2
    rw [Category.assoc, QuadricPlane.chart_toPlane, QuadricAffine.chart_toBase_assoc, QuadricPlane.planeChart, QuadricCoordinates.chart, sub_point, swap_point]
    apply point_congr k
    intro l
    fin_cases l <;> simp [planeTuple, tuple20, swapAlg, mul_comm]
  · change QuadricPlane.chart k 1 1 ≫ QuadricPlane.toPlane k = planeMap k 3
    rw [QuadricPlane.chart_toPlane, QuadricAffine.chart_toBase_assoc, QuadricPlane.planeChart, QuadricCoordinates.chart, sub_point]
    apply point_congr k
    intro l
    fin_cases l <;> simp [planeTuple, tuple21, mul_comm]
  · change QuadricPlane.chartC k ≫ QuadricPlane.toPlane k = planeMap k 4
    rw [QuadricPlane.chartC_toPlane, QuadricPlane.planeChart, QuadricCoordinates.chart]
    apply point_congr k
    intro l
    fin_cases l <;> simp [planeTuple, tuple22, mul_comm]

end
end DelPezzo.QuadricMarked
