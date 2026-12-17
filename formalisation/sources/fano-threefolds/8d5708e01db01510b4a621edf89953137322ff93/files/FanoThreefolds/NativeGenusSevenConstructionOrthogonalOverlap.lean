import FanoThreefolds.NativeGenusSevenConstructionOverlapMatrices

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Matrix
open scoped Matrix
universe u
namespace FanoThreefolds.PanelE.GenusSeven.Orthogonal
open Spinor

private theorem familyMatrix_pivot {T : Scheme.{u}} (m : Fin 5 → Bool)
    (g : T ⟶ QuotientChart m) : normalizedPivotBlock m (familyMatrix m g) = 1 := by
  ext i j
  exact (Grassmannian.chartMatrix_apply_self (k := 5) (n := 10) (pivot m)
    (AffineSpace.toSpecMvPolyIntEquiv _ g) i j).trans
      (Matrix.one_apply (i := i) (j := j)).symm

/-- The two actual maps of the overlapping normalized spinor charts to the native
Grassmannian over k agree, retaining their full scheme-theoretic family. -/
theorem charts_agree_over {k : Type u} [Field k] {T : Scheme.{u}} (s : T ⟶ Spec (.of k))
    (j l : Fin 16) (a b : Fin 10 → Γ(T,⊤)) (c : Γ(T,⊤)ˣ)
    (scaled : chartVector j a = fun i => (c : Γ(T,⊤)) * chartVector l b i) :
    intoGrassmannianOver s (evenMask j) (graphChart _ a) =
      intoGrassmannianOver s (evenMask l) (graphChart _ b) := by
  classical
  let m := evenMask j
  let n := evenMask l
  let M := graph m a
  let N := graph n b
  let U := normalizedPivotBlock m N
  let V := normalizedPivotBlock n M
  obtain ⟨hU,hUV,_,_,hM⟩ := normalized_overlap j l a b c scaled
  have det : IsUnit ((familyMatrix n (graphChart n b)).submatrix id (pivot m)).det := by
    rw [graphChart_matrix]
    exact hU
  obtain ⟨g,hg⟩ := Grassmannian.exists_comp_chart_eq_of_isUnit_det
    (k := 5) (n := 10) (ι := pivot m) (κ := pivot n) (graphChart n b) det
  obtain ⟨E,_,mat⟩ := Grassmannian.exists_isUnit_det_chartMatrix_eq_mul
    (k := 5) (n := 10) (ι := pivot m) (κ := pivot n) g (graphChart n b) hg
  have hE : familyMatrix m g = E * N :=
    mat.trans (congrArg (E * ·) (graphChart_matrix n b))
  have eqEU : E * U = 1 := (normalizedPivotBlock_mul m E N).symm.trans
    ((congrArg (normalizedPivotBlock m) hE.symm).trans (familyMatrix_pivot m g))
  have eqEV : E = V := calc
    E = E * 1 := (Matrix.mul_one _).symm
    _ = E * (U*V) := congrArg (E*·) hUV.symm
    _ = (E*U)*V := (Matrix.mul_assoc _ _ _).symm
    _ = V := (congrArg (· * V) eqEU).trans (Matrix.one_mul V)
  have eqg : g = graphChart m a := familyMatrix_injective m
    (hE.trans ((congrArg (· * N) eqEV).trans (hM.symm.trans (graphChart_matrix m a).symm)))
  apply pullback.hom_ext
  · exact (intoGrassmannianOver_base s _ _).trans (intoGrassmannianOver_base s _ _).symm
  · calc
      _ = graphChart m a ≫ Grassmannian.chart 5 10 (pivot m) := pullback.lift_snd _ _ _
      _ = graphChart n b ≫ Grassmannian.chart 5 10 (pivot n) :=
        (congrArg (· ≫ Grassmannian.chart 5 10 (pivot m)) eqg.symm).trans hg
      _ = _ := (pullback.lift_snd _ _ _).symm

end FanoThreefolds.PanelE.GenusSeven.Orthogonal
