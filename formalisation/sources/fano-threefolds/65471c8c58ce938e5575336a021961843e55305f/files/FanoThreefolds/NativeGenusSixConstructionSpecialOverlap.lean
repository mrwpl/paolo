import FanoThreefolds.NativeGenusSixConstructionSpecialDirectionChart
import FanoThreefolds.PanelEPointProjAtlasTransitions

open CategoryTheory AlgebraicGeometry MvPolynomial Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open FanoThreefolds.PanelB.LinearSection FanoThreefolds.PanelE.PointProjAtlas

universe u

namespace FanoThreefolds.PanelE.GenusSix.DirectionChart

variable {k : Type u} [Field k]

/-- Constants and homogeneous direction ratios determine a ring map from a projective affine chart. -/
theorem ext_on_chart {n : ℕ} {Z : Scheme.{u}} (j : Z ⟶ AlgebraicGeometry.Proj (polyGrading k n))
    [IsClosedImmersion j] (a : Fin (n+1)) {R : Type*} [CommRing R]
    {f g : Γ(Z, subschemeChart j a) →+* R}
    (hc : ∀ t : k, f (chartPresentation j a (C t)) = g (chartPresentation j a (C t)))
    (hr : ∀ c, f (coordRatio j a c) = g (coordRatio j a c)) : f = g := by
  have generators : f.comp (chartPresentation j a) = g.comp (chartPresentation j a) := by
    apply MvPolynomial.ringHom_ext
    · exact hc
    · intro v
      change f (chartPresentation j a (X v)) = g (chartPresentation j a (X v))
      simpa only [coordRatio, dehomCoeff_X_succAbove] using hr (a.succAbove v)
  apply RingHom.ext
  intro x
  obtain ⟨p, rfl⟩ := chartPresentation_surjective j a x
  exact RingHom.congr_fun generators p

variable {ι : Type*} [CharZero k]
variable (G : ι → polyGrading k 6 2) (F : polyGrading k 7 2) (hc : Square.vertexScalar F ≠ 0)

noncomputable abbrev dirIncl := (closedQuadrics G).subschemeι
noncomputable abbrev sheetIncl := (closedQuadrics (fullForms G F)).subschemeι

theorem baseChartMap_ratio (a b : Fin 7) :
    baseChartMap G F hc a (coordRatio (dirIncl G) a b) = coordRatio (sheetIncl G F) a.succ b.succ := by
  simpa only [coordRatio, MvPolynomial.rename_X] using
    baseChartMap_directions G F hc a (X b)

private theorem dehom_constant {n : ℕ} (a : Fin (n+1)) (t : k) :
    dehomCoeff k a (C t) = C t := by simp [dehomCoeff_eq_aeval]

theorem baseChartMap_constant (a : Fin 7) (t : k) :
    baseChartMap G F hc a (chartPresentation (dirIncl G) a (C t)) =
      chartPresentation (sheetIncl G F) a.succ (C t) := by
  simpa only [MvPolynomial.rename_C, dehom_constant] using baseChartMap_directions G F hc a (C t)

private theorem ratio_cancel {A B : Type*} [CommRing A] [CommRing B] (m : A →+* B)
    {x y z : A} {x' y' z' : B} (u : IsUnit y') (h : x * y = z) (h' : x' * y' = z')
    (hy : m y = y') (hz : m z = z') : m x = x' := by
  apply u.mul_right_cancel
  exact ((congrArg (fun b : B => m x * b) hy.symm).trans (map_mul m x y).symm).trans
    ((congrArg m h).trans (hz.trans h'.symm))

/-- On each genuine pairwise intersection one ring homomorphism commutes with both chart restrictions. -/
theorem exists_overlapMap (a b : Fin 7) :
    ∃ m : Γ((closedQuadrics G).subscheme, intersectChart (dirIncl G) a b) →+*
          Γ((closedQuadrics (fullForms G F)).subscheme, intersectChart (sheetIncl G F) a.succ b.succ),
      m.comp (leftRes (dirIncl G) a b) =
        (leftRes (sheetIncl G F) a.succ b.succ).comp (baseChartMap G F hc a) ∧
      m.comp (rightRes (dirIncl G) a b) =
        (rightRes (sheetIncl G F) a.succ b.succ).comp (baseChartMap G F hc b) := by
  let j := dirIncl G
  let i := sheetIncl G F
  let A := Γ((closedQuadrics G).subscheme, intersectChart j a b)
  let B := Γ((closedQuadrics (fullForms G F)).subscheme, intersectChart i a.succ b.succ)
  let l := leftRes j a b
  let L := leftRes i a.succ b.succ
  let M := baseChartMap G F hc
  let f := L.comp (M a)
  letI := l.toAlgebra
  letI : IsLocalization.Away (coordRatio j a b) A := (overlap_localizations j a b).1
  have mapped (v : Fin 7) : f (coordRatio j a v) = L (coordRatio i a.succ v.succ) :=
    congrArg L (baseChartMap_ratio G F hc a v)
  have unit : IsUnit (f (coordRatio j a b)) :=
    (mapped b).symm ▸ ratio_isUnit i a.succ b.succ
  let m : A →+* B := IsLocalization.Away.lift (coordRatio j a b) (g := f) unit
  have left : m.comp l = f := IsLocalization.Away.lift_comp (coordRatio j a b) unit
  have left_ratio (v : Fin 7) : m (l (coordRatio j a v)) = L (coordRatio i a.succ v.succ) :=
    (RingHom.congr_fun left _).trans (mapped v)
  refine ⟨m, left, ext_on_chart j b ?_ ?_⟩
  · intro t
    change m (rightRes j a b (chartPresentation j b (C t))) = rightRes i a.succ b.succ (M b _)
    calc
      _ = m (l (chartPresentation j a (C t))) := congrArg m (constant_transition j a b t)
      _ = L (M a (chartPresentation j a (C t))) := RingHom.congr_fun left _
      _ = L (chartPresentation i a.succ (C t)) := congrArg L (baseChartMap_constant G F hc a t)
      _ = rightRes i a.succ b.succ (chartPresentation i b.succ (C t)) :=
        (constant_transition i a.succ b.succ t).symm
      _ = _ := congrArg (rightRes i a.succ b.succ) (baseChartMap_constant G F hc b t).symm
  · intro v
    have r : m (rightRes j a b (coordRatio j b v)) = rightRes i a.succ b.succ (coordRatio i b.succ v.succ) :=
      ratio_cancel m (ratio_isUnit i a.succ b.succ) (ratio_transition j a b v)
        (ratio_transition i a.succ b.succ v.succ) (left_ratio b) (left_ratio v)
    exact r.trans (congrArg (rightRes i a.succ b.succ) (baseChartMap_ratio G F hc b v).symm)

end FanoThreefolds.PanelE.GenusSix.DirectionChart
