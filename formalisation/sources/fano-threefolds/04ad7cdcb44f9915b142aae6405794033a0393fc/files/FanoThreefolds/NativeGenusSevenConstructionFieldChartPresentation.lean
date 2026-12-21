import FanoThreefolds.NativeGenusSevenConstructionFieldChartAlgebra

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Matrix

universe u
namespace FanoThreefolds.PanelE.GenusSeven.Orthogonal
noncomputable section

abbrev columnChart (c : Fin 5 ↪ Fin 10) : Scheme.{u} :=
  Spec (.of (MvPolynomial (Grassmannian.ChartIndex.{u} (k := 5) (n := 10) c) (ULift.{u} ℤ)))

def chartPointOver {k : Type u} [Field k] {T : Scheme.{u}} (s : T ⟶ Spec (.of k))
    (c : Fin 5 ↪ Fin 10) (y : T ⟶ columnChart c) :
    T ⟶ Grassmannian.schemeOver 5 10 (Spec (.of k)) :=
  pullback.lift s (y ≫ Grassmannian.chart 5 10 c) (terminal.hom_ext _ _)

theorem chartPointOver_base {k : Type u} [Field k] {T : Scheme.{u}}
    (s : T ⟶ Spec (.of k)) (c : Fin 5 ↪ Fin 10) (y : T ⟶ columnChart c) :
    chartPointOver s c y ≫ (Grassmannian.schemeOver.over 5 10 (Spec (.of k))).hom = s :=
  pullback.lift_fst _ _ _

theorem chartPointOver_toIntegral {k : Type u} [Field k] {T : Scheme.{u}}
    (s : T ⟶ Spec (.of k)) (c : Fin 5 ↪ Fin 10) (y : T ⟶ columnChart c) :
    chartPointOver s c y ≫ Grassmannian.schemeOver.toIntegral 5 10 (Spec (.of k)) =
      y ≫ Grassmannian.chart 5 10 c :=
  pullback.lift_snd _ _ _

def fieldChartMatrix (K : Type u) [Field K] (c : Fin 5 ↪ Fin 10) (y : Spec (.of K) ⟶ columnChart c) :
    Matrix (Fin 5) (Fin 10) K :=
  (Grassmannian.chartMatrix (k := 5) (n := 10) c (AffineSpace.toSpecMvPolyIntEquiv _ y)).map
    (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.toRingHom

theorem fieldChartMatrix_pivot (K : Type u) [Field K] (c : Fin 5 ↪ Fin 10)
    (y : Spec (.of K) ⟶ columnChart c) (i j : Fin 5) :
    fieldChartMatrix K c y i (c j) = if i = j then 1 else 0 := by
  let φ : Γ(Spec (.of K),⊤) ≃+* K := (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv
  let v := AffineSpace.toSpecMvPolyIntEquiv _ y
  change φ (Grassmannian.chartMatrix (k := 5) (n := 10) c v i (c j)) = _
  rw [Grassmannian.chartMatrix_apply_self (k := 5) (n := 10) c v i j]
  by_cases h : i = j
  · simpa only [if_pos h] using (φ.map_one : φ 1 = 1)
  · simpa only [if_neg h] using (φ.map_zero : φ 0 = 0)

/-- Testing a native minor on the actual field-valued chart agrees with testing
the minor evaluated in the coefficient field. -/
theorem fieldChartMatrix_unit_minor (K : Type u) [Field K] (c : Fin 5 ↪ Fin 10)
    (y : Spec (.of K) ⟶ columnChart c) (d : Fin 5 ↪ Fin 10) :
    IsUnit (((fieldChartMatrix K c y).submatrix id d).det) ↔
      IsUnit (((Grassmannian.chartMatrix (k := 5) (n := 10) c
        (AffineSpace.toSpecMvPolyIntEquiv _ y)).submatrix id d).det) :=
  isUnit_minor_change_ring (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv _ d

/-- A field-valued point of the native Grassmannian factors over an actual
coordinate chart, with its given structure morphism to the original field. -/
theorem fieldPoint_has_chart {k K : Type u} [Field k] [Field K]
    (p : Spec (.of K) ⟶ Grassmannian.schemeOver 5 10 (Spec (.of k))) :
    ∃ (c : Fin 5 ↪ Fin 10) (y : Spec (.of K) ⟶ columnChart c),
      p = chartPointOver (p ≫ (Grassmannian.schemeOver.over 5 10 (Spec (.of k))).hom) c y := by
  let b := p ≫ Grassmannian.schemeOver.toIntegral 5 10 (Spec (.of k))
  let s := p ≫ (Grassmannian.schemeOver.over 5 10 (Spec (.of k))).hom
  let x := IsLocalRing.closedPoint K
  obtain ⟨c,hc⟩ := Grassmannian.exists_mem_range_chart 5 10 (b x)
  have inside : Set.range b ⊆ Set.range (Grassmannian.chart 5 10 c) := by
    rintro _ ⟨z,rfl⟩
    exact (Subsingleton.elim z x).symm ▸ hc
  let y := IsOpenImmersion.lift (Grassmannian.chart 5 10 c) b inside
  have hy : y ≫ Grassmannian.chart 5 10 c = b := IsOpenImmersion.lift_fac _ _ _
  refine ⟨c,y,?_⟩
  apply pullback.hom_ext
  · exact (chartPointOver_base s c y).symm
  · exact hy.symm.trans (chartPointOver_toIntegral s c y).symm

end
end FanoThreefolds.PanelE.GenusSeven.Orthogonal
