import MiyaokaMori.AlgebraicGeometry.Proj.WeightedProj.WeightedPolynomialAtlas
import MiyaokaMori.AlgebraicGeometry.Proj.RelativeProj.RelativeProjProperOfCharts
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper

/-! The degree-zero ring and finite generation over it on a weighted
polynomial atlas. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u
namespace RationalCurves.WeightedAtlas
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

variable {X : Scheme.{u}} {S : X.GradedAffineAlgebra} {σ : Type u} {w : σ → ℕ}
  (P : S.WeightedPolynomialAtlas w) (hw : ∀ i, 0 < w i) (i : P.I)

def cover : X.OpenCover :=
  X.openCoverOfIsOpenCover (fun i => (P.chart i).toOpens) (by
    refine TopologicalSpace.IsOpenCover.mk ?_
    rw [eq_top_iff]
    intro x _
    obtain ⟨j,hj⟩ := P.covers x
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨j,hj⟩)

include hw in
theorem unit_bijective : Function.Bijective (S.unitZero (P.chart i)) := by
  constructor
  · intro x y h
    have e := congrArg (fun t => P.equiv i t.val) h
    change P.equiv i (S.toAffineAlgebra.unitHom (P.chart i) x) =
      P.equiv i (S.toAffineAlgebra.unitHom (P.chart i) y) at e
    rw [P.equiv_unit,P.equiv_unit] at e
    exact MvPolynomial.C_injective _ _ e
  · intro a
    let p := P.equiv i a.val
    have hp : MvPolynomial.IsWeightedHomogeneous w p 0 :=
      (P.equiv_grading i 0 _).mp a.property
    refine ⟨MvPolynomial.constantCoeff p,Subtype.ext ((P.equiv i).injective ?_)⟩
    change P.equiv i (S.toAffineAlgebra.unitHom (P.chart i) _) = p
    rw [P.equiv_unit]
    refine Eq.trans ?_ hp.weightedHomogeneousComponent_same
    simpa only [MvPolynomial.constantCoeff_eq] using
      (MvPolynomial.weightedHomogeneousComponent_zero (φ := p) (fun t => (hw t).ne')).symm

theorem finite [Finite σ] : Algebra.FiniteType (S.grading (P.chart i) 0)
    (S.toAffineAlgebra.sections (P.chart i)) := by
  rw [← RingHom.finiteType_algebraMap]
  apply RingHom.FiniteType.of_comp_finiteType (f := S.unitZero (P.chart i))
  let R := Γ(X,(P.chart i).toOpens)
  have ht : (algebraMap R (MvPolynomial σ R)).FiniteType :=
    RingHom.finiteType_algebraMap.mpr inferInstance
  have e : (algebraMap (S.grading (P.chart i) 0) (S.toAffineAlgebra.sections (P.chart i))).comp
      (S.unitZero (P.chart i)) = (P.equiv i).symm.toRingHom.comp (algebraMap R (MvPolynomial σ R)) := by
    ext x
    exact (P.equiv i).symm_apply_eq.mpr (P.equiv_unit i x).symm |>.symm
  rw [e]
  exact ht.comp_surjective (P.equiv i).symm.surjective

end
end RationalCurves.WeightedAtlas
