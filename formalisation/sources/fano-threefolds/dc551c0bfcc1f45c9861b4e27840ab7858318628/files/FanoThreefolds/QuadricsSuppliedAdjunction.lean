import FanoThreefolds.QuadricsSuppliedGeometry
import StacksFrontier.AlgebraicGeometry.Divisors.RegularImmersion.FlatNeighbourhood
import StacksFrontier.AlgebraicGeometry.RegularImmersion.ConormalSequence
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ExteriorPowerFunctorial
import StacksFrontier.AlgebraicGeometry.DeRham.Complex.BaseChange

section

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection twistNegTensorIsoUnit)
open Stacks.ProjectiveSpace.Cohomology
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds

attribute [local instance] recognitionDivisorInvertible

@[instance_reducible] noncomputable local instance quadricsConormalMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

private theorem conormal_cut_iso {Y : Scheme.{u}} (L M : Y.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property L]
    [AlgebraicGeometry.SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property M]
    (t : L.sections) (r : IsRegularSection Y.sheaf.obj Y.ringCatSheaf.property t)
    (a : M ⊗ L ≅ 𝟙_ Y.Modules) (I : Y.IdealSheafData)
    (h : zeroScheme Y L (t.eval (op ⊤)) = I) :
    Nonempty (Stacks.Conormal.conormalSheaf I.subschemeι ≅ (Scheme.Modules.pullback I.subschemeι).obj M) := by
  subst I
  exact ⟨(Stacks.ConormalSequenceUnramifiedPair.conormalSheafComparisonIso _).symm ≪≫
    conormalSheafZeroSchemeIso Y L t M a r⟩

/-- The conormal of each of the successive cuts is its actual restricted
negative quadratic twist, also for a singular intermediate quadric. -/
theorem quadrics_iterated_conormal_factors {k : Type u} [Field k] (F G : polyGrading k 5 2)
    (reg : IsRegularQuadricPair F G) :
    let Q := quadricIdeal k F
    let i := Q.subschemeι
    let D := (quadricIdeal k G).comap i
    Nonempty (Stacks.Conormal.conormalSheaf i ≅ quadricsTwist i (-2)) ∧
    Nonempty (Stacks.Conormal.conormalSheaf D.subschemeι ≅ quadricsTwist (D.subschemeι ≫ i) (-2)) := by
  intro Q i D
  let P := AlgebraicGeometry.Proj (polyGrading k 5)
  let T : ℤ → P.Modules := twistingSheaf (polyGrading k 5)
  let cover := Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 5
  letI : IsIntegral P := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 5
  letI (m : ℤ) : AlgebraicGeometry.SheafOfModules.IsInvertible P.sheaf.obj P.ringCatSheaf.property (T m) :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf (polyGrading k 5) cover m
  letI (m : ℤ) : AlgebraicGeometry.SheafOfModules.IsInvertible Q.subscheme.sheaf.obj
      Q.subscheme.ringCatSheaf.property (quadricsTwist i m) := isInvertible_pullbackObj i (T m)
  let t := Stacks.Divisors.sectionsOfTop (X := P) (T 2) (degreeSection (polyGrading k 5) 2 F)
  have ev : t.eval (op ⊤) = degreeSection (polyGrading k 5) 2 F :=
    Stacks.Divisors.sectionsOfTop_eval_top (X := P) _ _
  have hF := (quadrics_pair_cancel F G reg).1
  have rF := isRegularSection_of_eval_top_ne_zero (X := P) (T 2) t
    (ev.trans_ne (degreeSection_ne_zero k 5 2 F hF))
  constructor
  · exact conormal_cut_iso (T 2) (T (-2)) t rF
      (twistNegTensorIsoUnit (polyGrading k 5)
        (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin 6) k) 2)
      Q (congrArg (zeroScheme P (T 2)) ev)
  · let v := degreeSection (polyGrading k 5) 2 G
    let t' := quadricsSecondSection F G
    have ev' : t'.eval (op ⊤) = pullbackGlobalSections i (T 2) v :=
      Stacks.SheafOfModules.sectionsOfTop_eval_top _ _
    have eqD : zeroScheme Q.subscheme (quadricsTwist i 2) (t'.eval (op ⊤)) = D :=
      (congrArg (zeroScheme Q.subscheme (quadricsTwist i 2)) ev').trans
        (Stacks.Divisors.zeroScheme_pullback i (T 2) v)
    obtain ⟨e⟩ := conormal_cut_iso (quadricsTwist i 2) (quadricsTwist i (-2)) t'
      (quadrics_second_regular F G reg)
      (quadricsTwistProduct i (-2) 2 0 (by decide) ≪≫ quadricsTwistZero i) D eqD
    exact ⟨e ≪≫ (Scheme.Modules.pullbackComp D.subschemeι i).app (T (-2))⟩

/-- Transitivity of the conormal sequence for a regular immersion computes
the determinant on the two-equation intersection. -/
theorem quadrics_iterated_conormal_determinant {k : Type u} [Field k] (F G : polyGrading k 5 2)
    (reg : IsRegularQuadricPair F G) :
    let Q := quadricIdeal k F
    let D := (quadricIdeal k G).comap Q.subschemeι
    let j := D.subschemeι ≫ Q.subschemeι
    Nonempty (Scheme.Modules.exteriorPower (Stacks.Conormal.conormalSheaf j) 2 ≅ quadricsTwist j (-4)) := by
  intro Q D j
  let i := Q.subschemeι
  let a := D.subschemeι
  let P := AlgebraicGeometry.Proj (polyGrading k 5)
  let T : ℤ → P.Modules := twistingSheaf (polyGrading k 5)
  let M := quadricsTwist j (-2)
  let TS := Stacks.Immersion.conormalSequenceShortComplex a i
  have hD := quadrics_second_cartier F G reg
  have regD := Stacks.AlgebraicGeometry.isRegularImmersion_subschemeι_of_isEffectiveCartierDivisor D hD
  have hseq := Stacks.AlgebraicGeometry.RegularIdealSheaf.conormalSequence_shortExact a i
    (Stacks.AlgebraicGeometry.RegularIdealSheaf.isH1RegularImmersion_of_isKoszulRegularImmersion a
      (Stacks.AlgebraicGeometry.RegularIdealSheaf.isKoszulRegularImmersion_of_isRegularImmersion a regD))
  obtain ⟨⟨e₁⟩, ⟨e₃⟩⟩ := quadrics_iterated_conormal_factors F G reg
  let left : TS.X₁ ≅ M := (Scheme.Modules.pullback a).mapIso e₁ ≪≫
    (Scheme.Modules.pullbackComp a i).app (T (-2))
  let right : TS.X₃ ≅ M := e₃
  letI : Stacks.Ample.IsInvertibleModule P (T (-2)) :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf
      (polyGrading k 5) (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 5) (-2)
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible D.subscheme.presheaf D.subscheme.ringCatSheaf.2 M :=
    isInvertible_pullbackObj j (T (-2))
  have hrank := AlgebraicGeometry.SheafOfModules.isFiniteLocallyFreeOfRank_one_of_isInvertible D.subscheme M
  let pair := Scheme.Modules.exteriorPowerTensorExteriorPowerIso TS.f TS.g TS.zero hseq 1 0
    (hE' := AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.of_iso.{u,u,u} left.symm (h := hrank))
    (hE'' := AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.of_iso.{u,u,u} right.symm (h := hrank))
  exact ⟨pair.symm ≪≫ (whiskerRightIso (Scheme.Modules.exteriorPowerOneIsoSelf TS.X₁ ≪≫ left) _) ≪≫
    whiskerLeftIso M (Scheme.Modules.exteriorPowerOneIsoSelf TS.X₃ ≪≫ right) ≪≫
    quadricsTwistProduct j (-2) (-2) (-4) (by decide)⟩

end FanoThreefolds

end

section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds

@[instance_reducible] noncomputable local instance quadricsAdjunctionMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- Adjunction in codimension two, using the determinant of the conormal bundle
and the original coefficient morphism of projective five-space. -/
private noncomputable def quadrics_canonical_of_conormal {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 5)) [IsClosedImmersion j]
    [SmoothOfRelativeDimension 3 (j ≫ projToSpecCoeff k 5)]
    (e : Scheme.Modules.exteriorPower (Stacks.Conormal.conormalSheaf j) 2 ≅ quadricsTwist j (-4)) :
    canonicalBundle (j ≫ projToSpecCoeff k 5) ≅ quadricsTwist j (-2) := by
  let p := projToSpecCoeff k 5
  let w := canonicalBundle (j ≫ p)
  let T := quadricsTwist j
  letI : SmoothOfRelativeDimension 5 p :=
    Stacks.AlgebraicGeometry.ProjPolyChart.smoothOfRelativeDimension_projToSpecCoeff k 5
  letI : Smooth (j ≫ p) := SmoothOfRelativeDimension.smooth 3 (j ≫ p)
  let S := Stacks.ConormalSequenceRight.conormalShortComplex j p
  let cmp : S.X₁ ≅ Stacks.Conormal.conormalSheaf j :=
    Stacks.ConormalSequenceUnramifiedPair.conormalSheafComparisonIso j
  have rank₁ : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} S.X₁ 2 :=
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.of_iso.{u,u,u} cmp.symm
      (h := Stacks.Conormal.isFiniteLocallyFreeOfRank_conormalSheaf_of_smoothOfRelativeDimension j p 5 3)
  have rank₃ : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} S.X₃ 3 :=
    Stacks.Discriminant.isFiniteLocallyFreeOfRank_relativeDifferentials (j ≫ p) 3
  have seq := Stacks.ConormalSequenceRight.conormalShortComplex_shortExact j p inferInstance
  let det := Scheme.Modules.exteriorPowerTensorExteriorPowerIso S.f S.g S.zero seq 2 2
    (hE' := rank₁) (hE'' := rank₃)
  let left : Scheme.Modules.exteriorPower S.X₁ 2 ≅ T (-4) :=
    (Scheme.Modules.exteriorPowerFunctor X 2).mapIso cmp ≪≫ e
  have adj : T (-6) ≅ T (-4) ⊗ w :=
    ((Scheme.Modules.pullback j).mapIso
      (Stacks.AlgebraicGeometry.ProjEulerSequence.exteriorPowerRelativeDifferentialsIso k 5)).symm ≪≫
      Scheme.Modules.exteriorPowerPullbackIso j (Scheme.Hom.relativeDifferentials p) 5 ≪≫
      det.symm ≪≫ whiskerRightIso left w
  let inv : T 4 ⊗ T (-4) ≅ 𝟙_ X.Modules := quadricsTwistProduct j 4 (-4) 0 (by decide) ≪≫ quadricsTwistZero j
  exact (λ_ w).symm ≪≫ whiskerRightIso inv.symm w ≪≫ α_ (T 4) (T (-4)) w ≪≫
    whiskerLeftIso (T 4) adj.symm ≪≫ quadricsTwistProduct j 4 (-6) (-2) (by decide)

/-- Third relative forms on the supplied smooth two-quadric intersection are
the restricted Serre twist of degree minus two. -/
theorem quadrics_supplied_canonicalTwist {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 5)) [IsClosedImmersion j]
    (F G : polyGrading k 5 2) (reg : IsRegularQuadricPair F G)
    (ideal : j.ker = quadricIdeal k F ⊔ quadricIdeal k G) (smooth : Smooth (j ≫ projToSpecCoeff k 5)) :
    Nonempty (canonicalBundle (j ≫ projToSpecCoeff k 5) ≅ quadricsTwist j (-2)) := by
  let Q := quadricIdeal k F
  let D := (quadricIdeal k G).comap Q.subschemeι
  let i := D.subschemeι ≫ Q.subschemeι
  let p := projToSpecCoeff k 5
  letI : IsClosedImmersion i := inferInstanceAs (IsClosedImmersion (D.subschemeι ≫ Q.subschemeι))
  letI : Smooth (j ≫ p) := smooth
  obtain ⟨e, tr⟩ := quadrics_exists_iterated_presentation j F G ideal
  have tri : e.hom ≫ i = j := tr
  have base : e.hom ≫ (i ≫ p) = j ≫ p := by rw [← Category.assoc, tri]
  have back : e.inv ≫ (j ≫ p) = i ≫ p := by rw [← base, e.inv_hom_id_assoc]
  letI : Smooth (i ≫ p) := back ▸ (inferInstance : Smooth (e.inv ≫ (j ≫ p)))
  obtain ⟨var, _, hd⟩ := quadrics_supplied_geometry i F G reg (quadrics_composite_kernel F G) inferInstance
  letI : MMP.Mori.IsVariety k (i ≫ p) := var.toIsVariety
  letI : SmoothOfRelativeDimension 3 (i ≫ p) :=
    MMP.Intersection.smoothOfRelativeDimension_of_isVariety (i ≫ p) 3 hd
  let w := quadrics_canonical_of_conormal i (quadrics_iterated_conormal_determinant F G reg).some
  have sq : e.hom ≫ (i ≫ p) = (j ≫ p) ≫ 𝟙 _ := by rw [Category.comp_id, base]
  let g := Scheme.Hom.relativeDifferentialFormsMap e.hom (i ≫ p) (j ≫ p) (𝟙 _) sq 3
  letI : IsIso g := Scheme.Hom.isIso_relativeDifferentialFormsMap_of_etale
    e.hom (i ≫ p) (j ≫ p) (𝟙 _) sq 3
  let T := twistingSheaf (polyGrading k 5) (-2 : ℤ)
  exact ⟨(asIso g).symm ≪≫ (Scheme.Modules.pullback e.hom).mapIso w ≪≫
    (Scheme.Modules.pullbackComp e.hom i).app T ≪≫ (Scheme.Modules.pullbackCongr tri).app T⟩

end FanoThreefolds

end
