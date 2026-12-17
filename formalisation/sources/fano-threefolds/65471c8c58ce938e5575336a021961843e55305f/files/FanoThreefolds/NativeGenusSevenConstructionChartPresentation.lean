import FanoThreefolds.NativeGenusSevenConstructionSpinFrames
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.HypersurfaceSmooth

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
universe u v
namespace FanoThreefolds.PanelE.GenusSeven.Spinor
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
variable {k : Type u} [Field k] {R : Type v} [CommRing R]

/-- The homogeneous half-spin equations, or any additional linear rows, are
evaluated in the actual ring of the indicated ordinary projective chart. -/
theorem formsChartKernel {N : ℕ} {ι : Type*} (d : ι → ℕ)
    (F : ∀ i, polyGrading k N (d i)) (j : Fin (N + 1)) :
    let D := ⨆ i, PanelG.RegularCut.equationIdeal (F i)
    RingHom.ker (chartPresentation D.subschemeι j) =
      Ideal.span (Set.range fun i => dehomCoeff k j (F i).val) := by
  intro D
  let U : (AlgebraicGeometry.Proj (polyGrading k N)).affineOpens :=
    ⟨Proj.basicOpen (polyGrading k N) (X j), isAffineOpen_basicOpen_X (R := k) j⟩
  let e := sectionsChartEquiv k j
  let J := Ideal.span (Set.range fun i => dehomCoeff k j (F i).val)
  have eqn (i : ι) : (PanelG.RegularCut.equationIdeal (F i)).ideal U =
      Ideal.span {e (dehomCoeff k j (F i).val)} := by
    rw [← Scheme.IdealSheafData.ker_subschemeι (PanelG.RegularCut.equationIdeal (F i)),
      Scheme.Hom.ker_apply]
    exact ker_app_basicOpen_X_of_ker_eq_zeroScheme k (F i) _ (Scheme.IdealSheafData.ker_subschemeι _) j
  have ker : RingHom.ker (D.subschemeι.app U.1).hom = J.map e.toRingHom := by
    rw [← Scheme.Hom.ker_apply, Scheme.IdealSheafData.ker_subschemeι]
    dsimp only [D, J]
    rw [Scheme.IdealSheafData.ideal_iSup, iSup_apply, Ideal.span_range_eq_iSup, Ideal.map_iSup]
    congr 1
    funext i
    rw [Ideal.map_span, Set.image_singleton]
    exact eqn i
  change (RingHom.ker (D.subschemeι.app U.1).hom).comap e.toRingHom = J
  rw [ker]
  exact Ideal.comap_map_of_bijective e.toRingHom e.bijective (I := J)

def evaluateChart {N : ℕ} (κ : k →+* R) (j : Fin (N+1)) (z : Fin (N+1) → R) :
    MvPolynomial (Fin N) k →+* R := eval₂Hom κ (z ∘ j.succAbove)

theorem evaluateChart_dehom {N : ℕ} (κ : k →+* R) (j : Fin (N+1)) (z : Fin (N+1) → R)
    (hz : z j = 1) :
    (evaluateChart κ j z).comp (dehomCoeff k j) = eval₂Hom κ z := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [evaluateChart, dehomCoeff_eq_aeval]
  · intro i
    by_cases hi : i = j
    · subst i
      simp [dehomCoeff_X_self, hz]
    · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hi
      simp [dehomCoeff_X_succAbove, evaluateChart]

theorem evalCartanHom (φ : MvPolynomial (Fin 16) k →+* R) (i : Fin 10) :
    φ (cartanQuadrics k i).val = cartanValue (φ ∘ X) i := by
  have e : φ = eval₂Hom (φ.comp C) (φ ∘ X) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp
    · intro a; simp
  exact (DFunLike.congr_fun e _).trans (eval_cartanQuadrics (φ.comp C) (φ ∘ X) i)

def fullChartCoordinates {N : ℕ} (k : Type u) [Field k] (j : Fin (N+1)) :
    Fin (N+1) → MvPolynomial (Fin N) k := fun i => dehomCoeff k j (X i)

theorem evaluateChart_coordinates {N : ℕ} (κ : k →+* R) (j : Fin (N+1))
    (z : Fin (N+1) → R) (hz : z j = 1) :
    (evaluateChart κ j z) ∘ fullChartCoordinates k j = z := by
  funext i
  exact (DFunLike.congr_fun (evaluateChart_dehom κ j z hz) (X i)).trans (eval₂Hom_X' κ z i)

def graphMap (k : Type u) [Field k] (j : Fin 16) :
    MvPolynomial (Fin 15) k →+* MvPolynomial (Fin 10) k :=
  evaluateChart C j (chartVector j X)

theorem graphMap_coordinates (k : Type u) [Field k] (j : Fin 16) :
    (graphMap k j) ∘ fullChartCoordinates k j = chartVector j X :=
  evaluateChart_coordinates C j _ (chartVector_pivot j X)

theorem graphMap_relations (k : Type u) [Field k] (j : Fin 16) (i : Fin 10) :
    graphMap k j (dehomCoeff k j (cartanQuadrics k i).val) = 0 := by
  have eqn := DFunLike.congr_fun (evaluateChart_dehom (C (σ := Fin 10) (R := k)) j
    (chartVector j X) (chartVector_pivot j X)) (cartanQuadrics k i).val
  exact eqn.trans ((eval_cartanQuadrics _ _ i).trans (congrFun (chartVector_valid j (X (R := k))) i))

abbrev ChartRing (k : Type u) [Field k] (j : Fin 16) :=
  Γ((spinorIdeal k).subscheme, subschemeChart (spinorIdeal k).subschemeι j)

def schemeCoordinates (k : Type u) [Field k] (j : Fin 16) : Fin 16 → ChartRing k j :=
  (chartPresentation (spinorIdeal k).subschemeι j) ∘ fullChartCoordinates k j

theorem schemeCoordinates_pivot (k : Type u) [Field k] (j : Fin 16) :
    schemeCoordinates k j j = 1 := by
  simp [schemeCoordinates, fullChartCoordinates, dehomCoeff_X_self]

theorem schemeCoordinates_valid (k : Type u) [Field k] (j : Fin 16) :
    cartanValue (schemeCoordinates k j) = 0 := by
  funext i
  let φ := (chartPresentation (spinorIdeal k).subschemeι j).comp (dehomCoeff k j)
  have e := evalCartanHom φ i
  change cartanValue (φ ∘ X) i = 0
  rw [← e]
  change chartPresentation (spinorIdeal k).subschemeι j (dehomCoeff k j (cartanQuadrics k i).val) = 0
  apply RingHom.mem_ker.mp
  rw [show RingHom.ker (chartPresentation (spinorIdeal k).subschemeι j) = _ from
        formsChartKernel (fun _ : Fin 10 => 2) (cartanQuadrics k) j]
  exact Ideal.subset_span ⟨i,rfl⟩

end
end FanoThreefolds.PanelE.GenusSeven.Spinor
