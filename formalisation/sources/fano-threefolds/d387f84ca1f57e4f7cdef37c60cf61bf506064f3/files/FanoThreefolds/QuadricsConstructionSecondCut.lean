import FanoThreefolds.QuadricsConstructionCharts
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierAffineLocal
import StacksFrontier.AlgebraicGeometry.Divisors.SplitClosedImmersionIdeal

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds

/-- The inverse image of the second equation is Cartier on the first quadric.
The generators on the standard affine charts are the actual dehomogenizations. -/
theorem quadrics_second_cartier {k : Type u} [Field k] (F G : polyGrading k 5 2)
    (reg : IsRegularQuadricPair F G) :
    Stacks.Divisors.IsEffectiveCartierDivisor
      ((quadricIdeal k G).comap (quadricIdeal k F).subschemeι) := by
  let P := AlgebraicGeometry.Proj (polyGrading k 5)
  let Q := quadricIdeal k F
  let j := Q.subschemeι
  apply Stacks.Divisors.isEffectiveCartierDivisor_of_forall_exists_affineOpen
  intro x
  have covered : x ∈ (⨆ i : Fin 6, subschemeChart j i) := by
    rw [iSup_subschemeChart_eq_top j]
    trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp covered
  let U : P.affineOpens := ⟨Proj.basicOpen (polyGrading k 5) (MvPolynomial.X i),
    isAffineOpen_basicOpen_X (R := k) i⟩
  let V : Q.subscheme.affineOpens := ⟨subschemeChart j i, isAffineOpen_subschemeChart j i⟩
  let g := dehomCoeff k i G
  refine ⟨V.1, V.2, hi, chartPresentation j i g, quadrics_second_chart_regular F G reg i, ?_⟩
  have hg : (quadricIdeal k G).ideal U = Ideal.span {sectionsChartEquiv k i g} := by
    rw [← Scheme.IdealSheafData.ker_subschemeι (quadricIdeal k G), Scheme.Hom.ker_apply]
    exact ker_app_basicOpen_X_of_ker_eq_zeroScheme k G _ (Scheme.IdealSheafData.ker_subschemeι _) i
  rw [Stacks.IdealSheaf.ideal_comap_appLE (quadricIdeal k G) j U V le_rfl,
    hg, Ideal.map_span, Set.image_singleton, Scheme.Hom.appLE_eq_app] <;> rfl

/-- The actual section of the restricted quadratic twist induced by the second equation. -/
noncomputable def quadricsSecondSection {k : Type u} [Field k] (F G : polyGrading k 5 2) :
    (quadricsTwist (quadricIdeal k F).subschemeι 2).sections :=
  Stacks.SheafOfModules.sectionsOfTop _
    (pullbackGlobalSections (quadricIdeal k F).subschemeι (twistingSheaf (polyGrading k 5) 2)
      (degreeSection (polyGrading k 5) 2 G))

/-- The second Cartier cut is defined by the restricted homogeneous section. -/
theorem quadrics_second_regular {k : Type u} [Field k] (F G : polyGrading k 5 2)
    (reg : IsRegularQuadricPair F G) :
    IsRegularSection (quadricIdeal k F).subscheme.sheaf.obj
      (quadricIdeal k F).subscheme.ringCatSheaf.2 (quadricsSecondSection F G) := by
  let Q := quadricIdeal k F
  let j := Q.subschemeι
  let T := twistingSheaf (polyGrading k 5) (2 : ℤ)
  letI := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf
    (polyGrading k 5) (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 5) (2 : ℤ)
  let L := (Scheme.Modules.pullback j).obj T
  have hL : Stacks.Ample.IsInvertibleModule Q.subscheme L := isInvertible_pullbackObj j T
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible Q.subscheme.sheaf.obj
      Q.subscheme.ringCatSheaf.property L := hL
  let v := degreeSection (polyGrading k 5) 2 G
  have ev : (quadricsSecondSection F G).eval (op ⊤) = pullbackGlobalSections j T v :=
    Stacks.SheafOfModules.sectionsOfTop_eval_top L _
  have pull : zeroScheme Q.subscheme L (pullbackGlobalSections j T v) =
      (quadricIdeal k G).comap j := Stacks.Divisors.zeroScheme_pullback j T v
  apply (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection Q.subscheme L _).mp
  rw [ev, pull]
  exact quadrics_second_cartier F G reg

/-- The composite of the two cut morphisms has as its kernel precisely the
sum of the original equation ideals on projective five-space. -/
theorem quadrics_composite_kernel {k : Type u} [Field k] (F G : polyGrading k 5 2) :
    (((quadricIdeal k G).comap (quadricIdeal k F).subschemeι).subschemeι ≫
      (quadricIdeal k F).subschemeι).ker = quadricIdeal k F ⊔ quadricIdeal k G := by
  rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι,
    Stacks.IdealSheaf.map_comap_of_isClosedImmersion, Scheme.IdealSheafData.ker_subschemeι, sup_comm]

end FanoThreefolds
