import FanoThreefolds.NativeGenusTwelveRecognitionLinearComparison
import FanoThreefolds.NativeGenusTwelveConstructionPresentation
import FanoThreefolds.NativeGenusBoundTangentCentre

/-! The normalized pivot of the recovered graph. A polynomial in the
kernel of the actual Grassmannian chart vanishes on the graph after
division by its pivot. Homogeneity then descends this identity to
the original coordinate ring. -/

open AlgebraicGeometry CategoryTheory MvPolynomial
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
universe u v
namespace FanoThreefolds.PanelE.GenusTwelveRecognition.Ordered
open GenusTwelve (Column orderedDimension position universalFrame Polys ChartVars)
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

variable {k : Type u} [Field k] {R : Type v} [CommRing R]

def initial : Column := Fin.castAddEmb (n := 3) 4

def values (M : GenusTwelve.Frame R) (t : Fin (orderedDimension+1)) : R :=
  Grassmannian.plucker M ((Grassmannian.pluckerIndexEquiv 4 7).symm t)

theorem values_apply (M : GenusTwelve.Frame R) (q : Column) :
    values M (position q) = Grassmannian.plucker M q := by
  unfold values position
  rw [Equiv.symm_apply_apply]

theorem pivot_value (w : R) (x : Fin 3 → Fin 4 → R) :
    Grassmannian.plucker (Net.graph w x) initial = w^3 := by
  have eq : (Net.graph w x).submatrix id initial = w • (1 : Matrix (Fin 3) (Fin 3) R) := by
    ext i j
    change Net.graph w x i (Fin.castAdd 4 j) = _
    simp [Net.graph,Matrix.one_apply,mul_ite]
  rw [Grassmannian.plucker,eq,Matrix.det_smul,Matrix.det_one,Fintype.card_fin,mul_one]

/-- Concrete chart ring substitution agrees with the Plücker evaluation. -/
theorem cell_substitution (k : Type u) [Field k] (q : Column) :
    (aeval (R := k) (values (universalFrame k q))).toRingHom =
      (GenusTwelve.substitution k q).comp (dehomCoeff k (position q)) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    change aeval (values (universalFrame k q)) (C c) =
      GenusTwelve.substitution k q (dehomCoeff k (position q) (C c))
    rw [aeval_C,MvPolynomial.algebraMap_eq,dehomCoeff_eq_aeval,aeval_C,
      MvPolynomial.algebraMap_eq,GenusTwelve.substitution_C]
  · intro i
    obtain ⟨r,rfl⟩ := (Grassmannian.pluckerIndexEquiv 4 7).surjective i
    exact (aeval_X (R := k) (values (universalFrame k q)) (position r)).trans
      ((values_apply _ r).trans (GenusTwelve.substitution_dehom_X k q r).symm)

theorem cell_zero_iff (q : Column) (G : MvPolynomial (Fin (orderedDimension+1)) k) :
    aeval (values (universalFrame k q)) G = 0 ↔
      chartPresentation (GenusTwelve.embedding k) (position q)
        (dehomCoeff k (position q) G) = 0 := by
  let e := GenusTwelve.chartRing k q
  have eq : aeval (values (universalFrame k q)) G =
      e (chartPresentation (GenusTwelve.embedding k) (position q)
        (dehomCoeff k (position q) G)) := DFunLike.congr_fun (cell_substitution k q) G
  rw [eq]
  exact e.map_eq_zero_iff

private theorem cell_specialize {K : Type v} [Field K] [Algebra k K] (q : Column)
    (v : ChartVars.{u} q → K) (G : MvPolynomial (Fin (orderedDimension+1)) k)
    (zero : aeval (values (universalFrame k q)) G = 0) :
    aeval (values (Grassmannian.chartMatrix (k := 4) (n := 7) q v)) G = 0 := by
  let φ : Polys k q →ₐ[k] K := aeval v
  have entries : (universalFrame k q).map φ.toRingHom =
      Grassmannian.chartMatrix (k := 4) (n := 7) q v := by
    unfold universalFrame
    rw [← Grassmannian.chartMatrix_map (k := 4) (n := 7) q]
    exact congrArg (Grassmannian.chartMatrix (k := 4) (n := 7) q)
      (funext fun i => aeval_X (R := k) v i)
  have changeValues : (fun t => φ (values (universalFrame k q) t)) =
      values (Grassmannian.chartMatrix (k := 4) (n := 7) q v) := by
    rw [← entries]
    funext t
    exact (Grassmannian.plucker_map φ.toRingHom (universalFrame k q) _).symm
  have read := congrArg φ zero
  rw [comp_aeval_apply,changeValues,map_zero] at read
  exact read

private theorem normalize {K : Type v} [Field K]
    (M : GenusTwelve.Frame K) (c : K) (nc : c ≠ 0)
    (onPivot : ∀ i j, M i (initial j) = if i = j then c else 0) :
    ∃ v : ChartVars.{u} initial → K,
      M = c • Grassmannian.chartMatrix (k := 4) (n := 7) initial v := by
  let v : ChartVars.{u} initial → K := fun a => (M a.down.2 a.down.1.val) / c
  refine ⟨v,?_⟩
  ext i j
  rw [Matrix.smul_apply,smul_eq_mul]
  by_cases h : j ∈ Set.range initial
  · obtain ⟨l,rfl⟩ := h
    rw [onPivot,Grassmannian.chartMatrix_apply_self (k := 4) (n := 7) initial,mul_ite,mul_one,mul_zero]
  · rw [Grassmannian.chartMatrix_apply_of_notMem (k := 4) (n := 7) initial _ _ h]
    exact (mul_div_cancel₀ _ nc).symm

theorem graph_zero [IsDomain R] [Algebra k R]
    (w : R) (nw : w ≠ 0) (x : Fin 3 → Fin 4 → R)
    {d : ℕ} (F : polyGrading k orderedDimension d)
    (cell : aeval (values (universalFrame k initial)) F.val = 0) :
    aeval (values (Net.graph w x)) F.val = 0 := by
  let K := FractionRing R
  let φ := IsScalarTower.toAlgHom k R K
  have inj : Function.Injective φ := IsFractionRing.injective R K
  have pivot (i j : Fin 3) : (Net.graph w x).map φ.toRingHom i (initial j) =
      if i = j then φ w else 0 := by
    change φ (Net.graph w x i (Fin.castAdd 4 j)) = _
    simp [Net.graph,apply_ite φ]
  obtain ⟨v,eq⟩ := normalize.{u,v} _ _ ((map_ne_zero_iff φ inj).mpr nw) pivot
  let M := Grassmannian.chartMatrix (k := 4) (n := 7) initial v
  have read : (fun i => φ (values (Net.graph w x) i)) =
      fun i => φ w ^ 3 * values M i := by
    have mapped : (fun i => φ (values (Net.graph w x) i)) =
        values ((Net.graph w x).map φ.toRingHom) :=
      funext fun _ => (Grassmannian.plucker_map φ.toRingHom (Net.graph w x) _).symm
    rw [mapped,eq]
    funext i
    let q := (Grassmannian.pluckerIndexEquiv 4 7).symm i
    change Matrix.det (φ w • M.submatrix id q) = φ w ^ 3 * (M.submatrix id q).det
    rw [Matrix.det_smul,Fintype.card_fin]
  have scale : aeval (fun i => φ w ^ 3 * values M i) F.val =
      (φ w ^ 3) ^ d * aeval (values M) F.val :=
    Stacks.AlgebraicGeometry.PolyChart.eval₂_mul_left_of_isHomogeneous
      (algebraMap k K) _ _ F.property
  apply inj
  rw [comp_aeval_apply,read,scale,show aeval (values M) F.val = 0 from
    cell_specialize initial v F.val cell,mul_zero,map_zero]

theorem ordered_zero [IsDomain R] [Algebra k R]
    (w : R) (nw : w ≠ 0) (x : Fin 3 → Fin 4 → R)
    (z : Fin (orderedDimension+1) → R)
    (read : ∀ q : Column, w^2*z (position q) = Grassmannian.plucker (Net.graph w x) q)
    {d : ℕ} (F : polyGrading k orderedDimension d)
    (cell : aeval (values (universalFrame k initial)) F.val = 0) :
    aeval z F.val = 0 := by
  have h : values (Net.graph w x) = fun i => w^2 * z i := by
    funext i
    obtain ⟨q,rfl⟩ := (Grassmannian.pluckerIndexEquiv 4 7).surjective i
    exact (values_apply _ q).trans (read q).symm
  have scale : aeval (fun i => w^2 * z i) F.val = (w^2)^d * aeval z F.val :=
    Stacks.AlgebraicGeometry.PolyChart.eval₂_mul_left_of_isHomogeneous
      (algebraMap k R) _ _ F.property
  have vanish := graph_zero w nw x F cell
  rw [h,scale] at vanish
  exact (mul_eq_zero.mp vanish).resolve_left (pow_ne_zero _ (pow_ne_zero _ nw))

end
end FanoThreefolds.PanelE.GenusTwelveRecognition.Ordered
