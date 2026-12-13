import FanoThreefolds.PanelBPluckerFrame
import FanoThreefolds.PanelBProposal
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.HypersurfaceSmooth

section
open AlgebraicGeometry MvPolynomial
universe u
namespace FanoThreefolds.PanelB.Plucker
variable {R : Type*} [CommRing R]
theorem aeval_quadric {k : Type*} [Field k] [Algebra k R] (p : Fin 10 → R) (t : Fin 5) :
    MvPolynomial.aeval p (pluckerQuadrics k t).val = five p t := by
  fin_cases t <;> simp [pluckerQuadrics, threeTermQuadric, five]

end FanoThreefolds.PanelB.Plucker
end

section
open AlgebraicGeometry CategoryTheory MvPolynomial
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
universe u
namespace FanoThreefolds.PanelB.Plucker
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Affine chart of the simultaneous zero scheme, retaining the precise ideals
of sections and allowing different degrees among the defining equations. -/
theorem forms_chartKernel {k : Type u} [Field k] {ι : Type*} (d : ι → ℕ)
    (F : ∀ i, polyGrading k 9 (d i)) (j : Fin 10) :
    let D := ⨆ i, formIdeal k (d i) (F i)
    RingHom.ker (chartPresentation D.subschemeι j) =
      Ideal.span (Set.range fun i => dehomCoeff k j (F i).val) := by
  intro D
  let U : (AlgebraicGeometry.Proj (polyGrading k 9)).affineOpens :=
    ⟨Proj.basicOpen (polyGrading k 9) (X j), isAffineOpen_basicOpen_X (R := k) j⟩
  let e := sectionsChartEquiv k j
  let J := Ideal.span (Set.range fun i => dehomCoeff k j (F i).val)
  have eqn (i : ι) : (formIdeal k (d i) (F i)).ideal U =
      Ideal.span {e (dehomCoeff k j (F i).val)} := by
    rw [← Scheme.IdealSheafData.ker_subschemeι (formIdeal k (d i) (F i)), Scheme.Hom.ker_apply]
    exact ker_app_basicOpen_X_of_ker_eq_zeroScheme k (F i) _
      (Scheme.IdealSheafData.ker_subschemeι _) j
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

theorem plucker_chartKernel (k : Type u) [Field k] (j : Fin 10) :
    RingHom.ker (chartPresentation (pluckerIdeal k).subschemeι j) =
      Ideal.span (Set.range fun i : Fin 5 => dehomCoeff k j (pluckerQuadrics k i).val) :=
  forms_chartKernel (fun _ : Fin 5 => 2) (pluckerQuadrics k) j

noncomputable def coordinates (k : Type u) [Field k] (t v : Fin 10) :
    Γ((pluckerIdeal k).subscheme, subschemeChart (pluckerIdeal k).subschemeι t) :=
  chartPresentation (pluckerIdeal k).subschemeι t (dehomCoeff k t (X v))

theorem coordinate_pivot (k : Type u) [Field k] (t : Fin 10) : coordinates k t t = 1 := by
  rw [coordinates, dehomCoeff_X_self, map_one]

theorem coordinate_equations (k : Type u) [Field k] (t : Fin 10) (i : Fin 5) :
    five (coordinates k t) i = 0 := by
  let hom := (chartPresentation (pluckerIdeal k).subschemeι t).comp (dehomCoeff k t)
  have eval : hom (pluckerQuadrics k i).val = five (coordinates k t) i := by
    fin_cases i <;> simp [pluckerQuadrics, threeTermQuadric, five, coordinates, hom]
  rw [← eval]
  change chartPresentation (pluckerIdeal k).subschemeι t
    (dehomCoeff k t (pluckerQuadrics k i).val) = 0
  apply RingHom.mem_ker.mp
  rw [plucker_chartKernel]
  exact Ideal.subset_span ⟨i, rfl⟩

theorem chartMinor_recovery (k : Type u) [Field k] (t : Fin 10) :
    matrixMinors (Grassmannian.chartMatrix (k := 3) (n := 5) (plus t)
      (pivotCoords.{u} (coordinates k t) t)) = coordinates k t := by
  rw [chartMatrix_recovered (coordinates k t) t (coordinate_pivot k t)]
  exact normalized_minors _ _ (coordinate_pivot k t) (coordinate_equations k t)

end FanoThreefolds.PanelB.Plucker
end

section
open AlgebraicGeometry CategoryTheory MvPolynomial
open Stacks.ProjectiveChart
universe u
namespace FanoThreefolds.PanelB.Plucker
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev Variables (t : Fin 10) := Grassmannian.ChartIndex.{u} (k := 3) (n := 5) (plus t)

noncomputable def universal (k : Type u) [Field k] (t : Fin 10) :
    Matrix (Fin 2) (Fin 5) (MvPolynomial (Variables.{u} t) k) :=
  Grassmannian.chartMatrix (k := 3) (n := 5) (plus t) MvPolynomial.X

noncomputable def chartMap (k : Type u) [Field k] (t : Fin 10) :
    MvPolynomial (Fin 9) k →ₐ[k] MvPolynomial (Variables.{u} t) k :=
  MvPolynomial.aeval (fun j => matrixMinors (universal k t) (t.succAbove j))

theorem chartMap_dehom (k : Type u) [Field k] (t : Fin 10) :
    (chartMap k t).toRingHom.comp (dehomCoeff k t) =
      (MvPolynomial.aeval (matrixMinors (universal k t))).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro a; simp [RingHom.comp_apply, dehomCoeff_eq_aeval, chartMap]
  · intro v
    by_cases ht : v = t
    · subst v
      simp [dehomCoeff_X_self, matrixMinors, universal, Grassmannian.plucker_chartMatrix_self]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq ht
      simp [dehomCoeff_X_succAbove, chartMap]

theorem chartMap_relations (k : Type u) [Field k] (t : Fin 10) (i : Fin 5) :
    chartMap k t (dehomCoeff k t (pluckerQuadrics k i).val) = 0 := by
  change ((chartMap k t).toRingHom.comp (dehomCoeff k t)) (pluckerQuadrics k i).val = 0
  rw [chartMap_dehom]
  exact (aeval_quadric _ _).trans (five_on_minors _ _)

/-- The native chart variables evaluate in the actual ring of the five-equation chart. -/
noncomputable def recover (k : Type u) [Field k] (t : Fin 10) :
    MvPolynomial (Variables.{u} t) k →+*
      Γ((pluckerIdeal k).subscheme, subschemeChart (pluckerIdeal k).subschemeι t) :=
  eval₂Hom ((chartPresentation (pluckerIdeal k).subschemeι t).comp MvPolynomial.C)
    (pivotCoords (coordinates k t) t)

theorem recover_minor (k : Type u) [Field k] (t j : Fin 10) :
    recover k t (matrixMinors (universal k t) j) = coordinates k t j := by
  have mat : (universal k t).map (recover k t) =
      Grassmannian.chartMatrix (k := 3) (n := 5) (plus t) (pivotCoords (coordinates k t) t) := by
    have hv (a : Variables.{u} t) :
        recover k t (MvPolynomial.X a) = pivotCoords (coordinates k t) t a :=
      MvPolynomial.eval₂Hom_X' _ _ _
    exact ((Grassmannian.chartMatrix_map (k := 3) (n := 5) (plus t) (recover k t)
      (MvPolynomial.X (R := k))).symm).trans
        (congrArg (Grassmannian.chartMatrix (k := 3) (n := 5) (plus t)) (funext hv))
  rw [matrixMinors, ← Grassmannian.plucker_map, mat]
  exact congrFun (chartMinor_recovery k t) j

theorem recover_comp_chartMap (k : Type u) [Field k] (t : Fin 10) :
    (recover k t).comp (chartMap k t).toRingHom =
      chartPresentation (pluckerIdeal k).subschemeι t := by
  apply MvPolynomial.ringHom_ext
  · intro a; simp [chartMap, recover]
  · intro a
    simp [chartMap, recover_minor, coordinates, dehomCoeff_X_succAbove]

/-- The kernel of the ten-minor substitution on every ordinary affine projective chart is
exactly the kernel defining the five-quadric closed subscheme. The reverse inclusion uses
the recovered matrix on that same closed subscheme and so detects nilpotents as well. -/
theorem chartMap_kernel (k : Type u) [Field k] (t : Fin 10) :
    RingHom.ker (chartMap k t).toRingHom =
      RingHom.ker (chartPresentation (pluckerIdeal k).subschemeι t) := by
  apply le_antisymm
  · intro b hb
    rw [← recover_comp_chartMap]
    exact RingHom.mem_ker.mpr (by
      change recover k t (chartMap k t b) = 0
      rw [show chartMap k t b = 0 from RingHom.mem_ker.mp hb, map_zero])
  · rw [plucker_chartKernel, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact RingHom.mem_ker.mpr (chartMap_relations k t i)

end FanoThreefolds.PanelB.Plucker
end
