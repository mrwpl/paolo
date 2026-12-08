import FanoThreefolds.QuadricsConstructionSections
import FanoThreefolds.QuadricsEmbedded
import StacksFrontier.AlgebraicGeometry.Algebraization.CoherentTripleInvertible
import StacksFrontier.AlgebraicGeometry.ModuleLimits.AffineTilde
import FanoThreefolds.CubicAdjunction

section

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.ProjectiveSpace.Cohomology
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds

private theorem quadrics_bijective_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (L : Z.Modules) (hg : Function.Bijective (pullbackGlobalSections g L))
    (hf : Function.Bijective (pullbackGlobalSections f ((Scheme.Modules.pullback g).obj L))) :
    Function.Bijective (pullbackGlobalSections (f ≫ g) L) := by
  let e := (Scheme.Modules.pullbackComp f g).app L
  have he : Function.Bijective (e.hom.app ⊤) :=
    ⟨Function.LeftInverse.injective (Scheme.Modules.app_inv_app e ⊤),
      Function.RightInverse.surjective (Scheme.Modules.app_inv_app e.symm ⊤)⟩
  rw [← pullbackGlobalSections_comp_hom f g L]
  exact he.comp (hf.comp hg)

/-- Low-degree global sections on the supplied scheme are precisely restrictions
of ambient forms, via the given closed immersion. -/
theorem quadrics_supplied_sections {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 5)) [IsClosedImmersion j]
    (F G : polyGrading k 5 2) (reg : IsRegularQuadricPair F G)
    (ideal : j.ker = quadricIdeal k F ⊔ quadricIdeal k G) (n : ℤ) (hn : n ≤ 1) :
    Function.Bijective (pullbackSectionTop j (twistingSheaf (polyGrading k 5) n)) := by
  let Q := quadricIdeal k F
  let D := (quadricIdeal k G).comap Q.subschemeι
  let i := D.subschemeι ≫ Q.subschemeι
  let T := twistingSheaf (polyGrading k 5) n
  obtain ⟨e, tr⟩ := quadrics_exists_iterated_presentation j F G ideal
  have hj : e.hom ≫ i = j := tr
  have h₁ := quadrics_first_sections F (quadrics_pair_cancel F G reg).1 n hn
  have h₂ := quadrics_second_sections F G reg n hn
  have hi : Function.Bijective (pullbackGlobalSections i T) :=
    quadrics_bijective_comp D.subschemeι Q.subschemeι T h₁ h₂
  have he := Stacks.Algebraization.bijective_pullbackGlobalSections_of_isIso_unit e.hom
    ((Scheme.Modules.pullback i).obj T)
  have hj' : Function.Bijective (pullbackGlobalSections j T) := hj ▸
    quadrics_bijective_comp e.hom i T hi he
  exact (funext (pullbackGlobalSections_eq_pullbackSectionTop j T)) ▸ hj'

/-- The dimensions of O and O(1) over the original field are one and six. -/
theorem quadrics_supplied_section_ranks {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 5)) [IsClosedImmersion j]
    (F G : polyGrading k 5 2) (reg : IsRegularQuadricPair F G)
    (ideal : j.ker = quadricIdeal k F ⊔ quadricIdeal k G) :
    let s := j ≫ projToSpecCoeff k 5
    Module.finrank k (globalSectionsOverField k s (quadricsTwist j 0)) = 1 ∧
    Module.finrank k (globalSectionsOverField k s (quadricsTwist j 1)) = 6 := by
  intro s
  let p := projToSpecCoeff k 5
  let T : ℤ → (AlgebraicGeometry.Proj (polyGrading k 5)).Modules := twistingSheaf (polyGrading k 5)
  have rank (n : ℤ) (lo : 0 ≤ n) (hi : n ≤ 1) :
      Module.finrank k (globalSectionsOverField k s (quadricsTwist j n)) =
      (6 + n.toNat - 1).choose n.toNat := by
    have hb : Function.Bijective (recognitionRestriction p (T n) j) :=
      quadrics_supplied_sections j F G reg ideal n hi
    refine (LinearEquiv.ofBijective (recognitionRestriction p (T n) j) hb).finrank_eq.symm.trans
      ((finrank_globalSectionsOverField k p (T n)).trans
        ((cohomologyOverFieldIsoRestrictScalarsCoeffScalar k 5 (T n) 0).toLinearEquiv.finrank_eq.trans ?_))
    change Module.finrank k (twistCohomology k 5 n 0) = _
    rw [(twistCohomologyIsoHomogeneous k 5 n lo).toLinearEquiv.finrank_eq,
      MvPolynomial.finrank_homogeneousSubmodule, Fintype.card_fin]
  exact ⟨(rank 0 (by decide) (by decide)).trans (by decide),
    (rank 1 (by decide) (by decide)).trans (by decide)⟩

end FanoThreefolds

end

section

open AlgebraicGeometry CategoryTheory MonoidalCategory TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.AlgebraicGeometry.ProjBaseChange (polynomialComparison)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.ProjectiveSpace.Cohomology
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds

@[instance_reducible] noncomputable local instance quadricsSuppliedGeometryMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

noncomputable def quadricsTwistZero {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 5)) :
    quadricsTwist j 0 ≅ 𝟙_ X.Modules :=
  (Scheme.Modules.pullback j).mapIso
      (Stacks.AlgebraicGeometry.ProjEulerSequence.twistingSheafZeroIsoUnit (polyGrading k 5)) ≪≫
    pullbackObjUnitIsoUnit j

noncomputable def quadricsTwistProduct {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 5)) (a b c : ℤ) (h : a+b=c) :
    quadricsTwist j a ⊗ quadricsTwist j b ≅ quadricsTwist j c :=
  (Stacks.Tag01VSPullbackTensor.schemePullbackTensorIso j _ _).symm ≪≫
    (Scheme.Modules.pullback j).mapIso
      (Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.twistMultiplicationIso (polyGrading k 5)
        (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 5) a b ≪≫
        eqToIso (congrArg (twistingSheaf (polyGrading k 5)) h))

/-- Even a singular regular intersection is connected; all of its global
functions are constants from the original field. -/
theorem quadrics_supplied_connected {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 5)) [IsClosedImmersion j]
    (F G : polyGrading k 5 2) (reg : IsRegularQuadricPair F G)
    (ideal : j.ker = quadricIdeal k F ⊔ quadricIdeal k G) : ConnectedSpace X := by
  let s := j ≫ projToSpecCoeff k 5
  have h0 := (quadrics_supplied_section_ranks j F G reg ideal).1
  let e := quadricsTwistZero j
  have hunit : Module.finrank k (cohomologyOverField k s (_root_.SheafOfModules.unit X.ringCatSheaf) 0) = 1 :=
    (finrank_cohomologyOverField_eq_of_iso k s e 0).symm.trans
      ((finrank_globalSectionsOverField k s (quadricsTwist j 0)).symm.trans h0)
  letI : Algebra k Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ s.appTop).hom.toAlgebra
  have hglobal : Module.finrank k Γ(X, ⊤) = 1 :=
    (finrank_cohomologyOverField_zero_unit_eq_finrank_globalSections k s).symm.trans hunit
  letI := isIso_globalSections_of_finrank_eq_one s hglobal
  exact connectedSpace_of_isIso_globalSections k s

/-- The supplied smooth complete intersection is a projective integral
threefold over its coefficient field. -/
theorem quadrics_supplied_geometry {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 5)) [IsClosedImmersion j]
    (F G : polyGrading k 5 2) (reg : IsRegularQuadricPair F G)
    (ideal : j.ker = quadricIdeal k F ⊔ quadricIdeal k G)
    (smooth : Smooth (j ≫ projToSpecCoeff k 5)) :
    IsProjectiveVariety k (j ≫ projToSpecCoeff k 5) ∧ IsIntegral X ∧ topologicalKrullDim X = 3 := by
  let p := projToSpecCoeff k 5
  let s := j ≫ p
  letI : Smooth s := smooth
  letI : IsProper p := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 5
  letI : IsProper s := inferInstanceAs (IsProper (j ≫ p))
  letI : ConnectedSpace X := quadrics_supplied_connected j F G reg ideal
  letI : IsIntegral X := Stacks.Chow.isIntegral_of_connectedSpace_of_smooth s
  letI : IsVariety k s := {}
  let b := (polynomialComparison k 5).iso
  have hb : b.hom ≫ p = (projectiveSpaceOver 5 (Spec (.of k)) ↘ Spec (.of k)) :=
    (polynomialComparison k 5).toBase
  have hp : IsProjectiveVariety k s :=
    (isProjectiveVariety_iff k s).2 ⟨inferInstance, ⟨5, j ≫ b.inv, inferInstance, by
      rw [Category.assoc, ← hb, b.inv_hom_id_assoc]⟩⟩
  let Q := quadricIdeal k F
  let D := (quadricIdeal k G).comap Q.subschemeι
  letI : LocallyOfFiniteType p := inferInstanceAs (LocallyOfFiniteType p)
  letI : LocallyOfFiniteType Q.subschemeι := quadrics_cut_locallyOfFiniteType _
  letI : LocallyOfFiniteType D.subschemeι := quadrics_cut_locallyOfFiniteType _
  letI : LocallyOfFiniteType (Q.subschemeι ≫ p) := locallyOfFiniteType_comp _ _
  letI : LocallyOfFiniteType (D.subschemeι ≫ Q.subschemeι ≫ p) := locallyOfFiniteType_comp _ _
  obtain ⟨e, _⟩ := quadrics_exists_iterated_presentation j F G ideal
  letI : Nonempty D.subscheme := ⟨e.hom (Classical.choice (inferInstance : Nonempty X))⟩
  have hd : topologicalKrullDim D.subscheme = 3 :=
    topologicalKrullDim_eq_of_relativeDimension (D.subschemeι ≫ Q.subschemeι ≫ p)
      (quadrics_iterated_relativeDimension F G reg)
  exact ⟨hp, inferInstance,
    (IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph).trans hd⟩

end FanoThreefolds

end
