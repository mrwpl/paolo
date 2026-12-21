import FanoThreefolds.NativeGenusBoundLineCharts
import FanoThreefolds.NativeGenusBoundLineObstruction

open AlgebraicGeometry CategoryTheory TopologicalSpace Polynomial
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelE.PointProjAtlas

universe u v
namespace FanoThreefolds.PanelE.GenusBound.GenericLine
open Projection

attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

variable {k : Type u} [Field k] {n : ℕ} {Y : Scheme.{u}}
  (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k n)) [IsClosedImmersion j] (a b : Fin (n+1))
  {K : Type v} [Field K] [Algebra k K]

def lineValues (c d : Fin (n+1) → K) (r : Fin (n+1)) : K[X] := C (c r) + Polynomial.X * C (d r)

/-- The two charts really send the coordinate sections to linear
polynomials. The first chart also realizes the prescribed generic point. -/
theorem affine_line_maps [IsIntegral Y] [Nonempty (subschemeChart j a)]
    [Nonempty (subschemeChart j b)] (c d : Fin (n+1) → K)
    (ca : c a = 1) (cb : c b = 0) (da : d a = 0) (db : d b = 1)
    (s : K) (rep : presents k (j (genericPoint Y)) (fun i => c i + s * d i))
    (line : ∀ G ∈ (j (genericPoint Y)).asHomogeneousIdeal.toIdeal,
      MvPolynomial.aeval (lineVariables c d) G = 0) :
    ∃ (φ : chart j a →+* K[X]) (ψ : chart j b →+* K[X]),
      (∀ r : k, φ (normalized j a (MvPolynomial.C r)) = algebraMap k K[X] r) ∧
      (∀ r : k, ψ (normalized j b (MvPolynomial.C r)) = algebraMap k K[X] r) ∧
      (∀ i, φ (coordRatio j a i) = lineValues c d i) ∧
      (∀ i, ψ (coordRatio j b i) = lineValues d c i) ∧
      φ (coordRatio j a b) = Polynomial.X ∧ Function.Injective (fun r => aeval s (φ r)) := by
  have first (G) (mem : G ∈ (j (genericPoint Y)).asHomogeneousIdeal.toIdeal) :
      MvPolynomial.aeval (lineValues c d) G = 0 := by
    have v : lineValues c d = (fun i => (1 : K[X]) * algebraMap K K[X] (c i) +
        Polynomial.X * algebraMap K K[X] (d i)) := by
      funext i
      change C (c i) + Polynomial.X * C (d i) = 1 * C (c i) + Polynomial.X * C (d i)
      rw [one_mul]
    rw [v]
    exact specialize_line c d 1 Polynomial.X G (line G mem)
  have last (G) (mem : G ∈ (j (genericPoint Y)).asHomogeneousIdeal.toIdeal) :
      MvPolynomial.aeval (lineValues d c) G = 0 := by
    have v : lineValues d c = (fun i => (Polynomial.X : K[X]) * algebraMap K K[X] (c i) +
        1 * algebraMap K K[X] (d i)) := by
      funext i
      change C (d i) + Polynomial.X * C (c i) = Polynomial.X * C (c i) + 1 * C (d i)
      rw [one_mul,add_comm]
    rw [v]
    exact specialize_line c d Polynomial.X 1 G (line G mem)
  obtain ⟨φ,hφ⟩ := chart_evaluation j a (lineValues c d) (by simp [lineValues,ca,da]) first
  obtain ⟨ψ,hψ⟩ := chart_evaluation j b (lineValues d c) (by simp [lineValues,cb,db]) last
  have coords (i) : φ (coordRatio j a i) = lineValues c d i :=
    (hφ (MvPolynomial.X i)).trans (MvPolynomial.aeval_X _ i)
  refine ⟨φ,ψ,fun r => (hφ _).trans (MvPolynomial.aeval_C _ r),
    fun r => (hψ _).trans (MvPolynomial.aeval_C _ r),coords,
    fun i => (hψ (MvPolynomial.X i)).trans (MvPolynomial.aeval_X _ i),?_,?_⟩
  · simp [coords,lineValues,cb,db]
  · let ev := (aeval s : K[X] →ₐ[K] K).restrictScalars k
    have changeValue : (fun i => ev (lineValues c d i)) = (fun i => c i + s * d i) := by
      funext i
      change aeval s (lineValues c d i) = _
      simp [lineValues]
      exact mul_comm _ _
    refine chart_point_injective j a (ev.toRingHom.comp φ) _ ?_ rep
    intro f
    change ev (φ (normalized j a f)) = _
    rw [hφ,MvPolynomial.comp_aeval_apply,changeValue]

abbrev overlap : Type u := Γ(Y,intersectChart j a b)

private theorem constants (r : k) :
    rightRes j a b (normalized j b (MvPolynomial.C r)) =
      leftRes j a b (normalized j a (MvPolynomial.C r)) := by
  simpa only [normalized,RingHom.comp_apply,dehomCoeff_eq_aeval,MvPolynomial.aeval_C,
    MvPolynomial.algebraMap_eq] using constant_transition j a b r

private theorem inverse_values (c d : Fin (n+1) → K) (r : Fin (n+1)) :
    aeval (parameter K)⁻¹ (lineValues d c r) * parameter K =
      aeval (parameter K) (lineValues c d r) := by
  have nz : parameter K ≠ 0 := (transcendental_fraction K).ne_zero
  simp only [lineValues,map_add,map_mul,aeval_X,aeval_C]
  field_simp <;> ring

set_option maxHeartbeats 450000 in
/-- Localize on the intersection and compare its two restrictions on
the actual coordinate ratios. -/
theorem line_overlap (c d : Fin (n+1) → K)
    (φ : chart j a →+* K[X]) (ψ : chart j b →+* K[X])
    (leftC : ∀ r : k, φ (normalized j a (MvPolynomial.C r)) = algebraMap k K[X] r)
    (rightC : ∀ r : k, ψ (normalized j b (MvPolynomial.C r)) = algebraMap k K[X] r)
    (leftX : ∀ i, φ (coordRatio j a i) = lineValues c d i)
    (rightX : ∀ i, ψ (coordRatio j b i) = lineValues d c i)
    (t : φ (coordRatio j a b) = Polynomial.X) :
    ∃ χ : overlap j a b →+* lineField K,
      (∀ x, χ (leftRes j a b x) = aeval (parameter K) (φ x)) ∧
      (∀ y, χ (rightRes j a b y) = aeval (parameter K)⁻¹ (ψ y)) := by
  let l := leftRes j a b
  letI : Algebra (chart j a) (overlap j a b) := l.toAlgebra
  letI : IsLocalization.Away (coordRatio j a b) (overlap j a b) := (overlap_localizations j a b).1
  let f := (aeval (parameter K) : K[X] →ₐ[K] lineField K).toRingHom.comp φ
  let g := (aeval (parameter K)⁻¹ : K[X] →ₐ[K] lineField K).toRingHom.comp ψ
  have value : f (coordRatio j a b) = parameter K := by
    change aeval (parameter K) (φ (coordRatio j a b)) = _
    rw [t,aeval_X]
  have nz : parameter K ≠ 0 := (transcendental_fraction K).ne_zero
  have unit : IsUnit (f (coordRatio j a b)) := value.symm ▸ isUnit_iff_ne_zero.mpr nz
  let χ : overlap j a b →+* lineField K :=
    IsLocalization.Away.lift (coordRatio j a b) (g := f) unit
  have first : χ.comp l = f := IsLocalization.Away.lift_comp (coordRatio j a b) unit
  have evalL (x) : χ (leftRes j a b x) = aeval (parameter K) (φ x) := RingHom.congr_fun first x
  refine ⟨χ,evalL,?_⟩
  have other : χ.comp (rightRes j a b) = g := by
    apply chart_ext j b
    · intro r
      change χ (rightRes j a b (normalized j b (MvPolynomial.C r))) =
        aeval (parameter K)⁻¹ (ψ (normalized j b (MvPolynomial.C r)))
      rw [constants,evalL,leftC,rightC,IsScalarTower.algebraMap_apply k K K[X]]
      change aeval (parameter K) (C (algebraMap k K r)) =
        aeval (parameter K)⁻¹ (C (algebraMap k K r))
      rw [aeval_C,aeval_C]
    · intro i
      change χ (rightRes j a b (coordRatio j b i)) =
        aeval (parameter K)⁻¹ (ψ (coordRatio j b i))
      apply mul_right_cancel₀ nz
      have e := congrArg χ (ratio_transition j a b i)
      rw [map_mul,evalL,t,aeval_X,evalL,leftX] at e
      rw [rightX,inverse_values]
      exact e
  exact fun y => RingHom.congr_fun other y

end
end FanoThreefolds.PanelE.GenusBound.GenericLine
