import DelPezzo.OrdinaryBlowupSurface
import FanoThreefolds.PanelBEmbeddingQuadrics
import FanoThreefolds.PanelBRestartBoundCombined
import FanoThreefolds.PanelECompleteSystem
import FanoThreefolds.PanelEPrimitivePencil
import FanoThreefolds.PanelEProjectedBertini
import FanoThreefolds.PanelEProjectedSystems
import FanoThreefolds.PanelEResidualAlternative
import FanoThreefolds.PanelEResidualGeneration
import FanoThreefolds.PanelEResidualImageDimension
import FanoThreefolds.PanelEResidualIntersection
import MMP.AlgebraicGeometry.Intersection.SelfIntersectionHilbertDegree
import MMP.AlgebraicGeometry.Morphisms.SteinFactorization
import StacksFrontier.AlgebraicGeometry.Blowup.IsomorphismOffCenter.Basic
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.UFDExtensionInvertibleLocallyNoetherian
import StacksFrontier.AlgebraicGeometry.Divisors.Reflexive.DivisorClassFaithful
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.DepthCoherence.ReflexiveExtension
import StacksFrontier.AlgebraicGeometry.PicardUFD.ProjectiveSpace
import StacksFrontier.AlgebraicGeometry.ProjectiveFromSections.BaseChange
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.ProjectiveLineVanishing
import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Boundedness.BlowUpFirstCohomology
import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.QuadraticTransformations.DominateRationalMapDimTwo
import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.CohomologyModelBridge
import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.LerayFirstCohomologyExactness

section

open CategoryTheory AlgebraicGeometry Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
universe u

namespace FanoThreefolds.PanelE

/-- A proper dominant map from an irregularity-zero variety to a proper curve
factors through the polynomial projective line over the original field. The
first map induces the structure sheaf isomorphism required by the pencil test,
and the second map is finite. Neither curve is assumed smooth or normal. -/
theorem residualCurveMap_factors_projectiveLine {k : Type u} [Field k] [IsAlgClosed k]
    {S Y : Scheme.{u}} (p : S ⟶ Spec (.of k)) (q : Y ⟶ Spec (.of k))
    [IsVariety k p] [IsProper q] (dy : topologicalKrullDim Y = 1)
    (f : S ⟶ Y) [IsProper f] [IsDominant f] (overK : f ≫ q = p)
    (van : Subsingleton (cohomologyOverField k p (SheafOfModules.unit S.ringCatSheaf) 1)) :
    ∃ (h : S ⟶ AlgebraicGeometry.Proj (polyGrading k 1))
      (a : AlgebraicGeometry.Proj (polyGrading k 1) ⟶ Y),
      h ≫ a = f ∧ h ≫ projToSpecCoeff k 1 = p ∧ a ≫ q = projToSpecCoeff k 1 ∧
      IsProper h ∧ Surjective h ∧ IsIso h.c ∧ IsFinite a := by
  obtain ⟨T,g,b,⟨stein⟩,properG,surG,apps,_,finiteB,varT,_⟩ :=
    MMP.Resolution.Bridges.exists_steinFactorization_of_isVariety p q f overK
  let r := b ≫ q
  letI : IsFinite b := finiteB
  letI : IsProper r := inferInstanceAs (IsProper (b ≫ q))
  letI : IsIntegral T := varT.toIsIntegral
  letI : IsDominant (g ≫ b) := stein.comp ▸ (inferInstance : IsDominant f)
  letI : IsDominant b := IsDominant.of_comp g b
  have dt : topologicalKrullDim T = 1 := (topologicalKrullDim_eq_of_isFinite_of_isDominant b).trans dy
  change Subsingleton (structureSheafH1 S) at van
  letI hv : Subsingleton (cohomologyOverField k r (SheafOfModules.unit T.ringCatSheaf) 1) :=
    ⟨fun x y => leraySmulEdge_injective g stein.structureSheaf (van.elim _ _)⟩
  letI := Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k r
  have zero : MMP.Mori.arithmeticGenus r = 0 :=
    (MMP.Mori.arithmeticGenus_eq_finrank_cohomologyOverField_one r dt.le).2.1.trans (by
      rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero])
  obtain ⟨e,tri⟩ := (MMP.Mori.arithmeticGenus_nonneg_and_eq_zero_iff r dt).2.mp zero
  let i := (projectiveLineIsoProj k).symm ≪≫ e
  have square : i.hom ≫ r = projToSpecCoeff k 1 := by
    rw [show i.hom = (projectiveLineIsoProj k).inv ≫ e.hom from rfl, Category.assoc, tri,
      ← projectiveLineIsoProj_hom_comp_projToSpecCoeff, Iso.inv_hom_id_assoc]
  letI : IsProper g := properG
  letI : Surjective g := surG
  refine ⟨g ≫ i.inv,i.hom ≫ b,?_,?_,?_,inferInstance,inferInstance,?_,inferInstance⟩
  · rw [Category.assoc,Iso.inv_hom_id_assoc,stein.comp]
  · rw [Category.assoc,← square,Iso.inv_hom_id_assoc]
    exact (Category.assoc g b q).symm.trans ((congrArg (· ≫ q) stein.comp).trans overK)
  · exact (Category.assoc i.hom b q).trans square
  · rw [NatTrans.isIso_iff_isIso_app, Opposite.op_surjective.forall]
    intro U
    change IsIso ((g ≫ i.inv).app U)
    rw [Scheme.Hom.comp_app]
    exact IsIso.comp_isIso' inferInstance (apps _)
end FanoThreefolds.PanelE

end

section

open CategoryTheory AlgebraicGeometry MonoidalCategory Opposite
open ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.ProjectiveSpace.Cohomology

universe u
namespace FanoThreefolds.PanelE

attribute [local instance] recognitionDivisorInvertible MvPolynomial.gradedAlgebra
@[instance_reducible] noncomputable local instance (S : Scheme.{u}) : MonoidalCategory S.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal S.sheaf.obj S.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

private theorem largeTwist {k : Type u} [Field k]
    (L : (AlgebraicGeometry.Proj (polyGrading k 1)).Modules) [inv : Stacks.Ample.IsInvertibleModule _ L]
    (rank : 3 ≤ Module.finrank k (globalSectionsOverField k (projToSpecCoeff k 1) L)) :
    ∃ m : ℕ, 2 ≤ m ∧ Nonempty (L ≅ twistingSheaf (polyGrading k 1) (m : ℤ)) := by
  let p := projToSpecCoeff k 1
  obtain ⟨z,⟨e⟩⟩ := Stacks.PicardUFD.exists_iso_twistingSheaf k L
    ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).2 inv)
  have hz : 3 ≤ Module.finrank k (twistCohomology k 1 z 0) := by
    apply le_of_le_of_eq rank
    exact (finrank_globalSectionsOverField k p L).trans
      ((finrank_cohomologyOverField_eq_of_iso k p e 0).trans
        (cohomologyOverFieldIsoRestrictScalarsCoeffScalar k 1 _ 0).toLinearEquiv.finrank_eq)
  have large : 2 ≤ z := by
    by_contra! small
    rcases lt_or_ge z 0 with neg | nn
    · letI := ModuleCat.subsingleton_of_isZero (isZero_twistCohomology_zero_of_neg k neg)
      rw [Module.finrank_zero_of_subsingleton] at hz
      omega
    · have two : z = 0 ∨ z = 1 := by omega
      rcases two with rfl | rfl
      · rw [(twistCohomologyIsoHomogeneous k 1 0 (by decide)).toLinearEquiv.finrank_eq,
          MvPolynomial.finrank_homogeneousSubmodule,Fintype.card_fin] at hz
        norm_num at hz
      · rw [(twistCohomologyIsoHomogeneous k 1 1 (by decide)).toLinearEquiv.finrank_eq,
          MvPolynomial.finrank_homogeneousSubmodule,Fintype.card_fin] at hz
        norm_num at hz
  refine ⟨z.toNat,by omega,?_⟩
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ z)]
  exact ⟨e⟩

/-- Any residual line of rank at least three pulled back from a proper curve
is a positive power (at least two) of an actual connected pencil on the
original variety. The given map to the curve need not have connected fibres. -/
theorem residualCurvePullback_is_pencilPower {k : Type u} [Field k] [IsAlgClosed k]
    {S Y : Scheme.{u}} (p : S ⟶ Spec (.of k)) (q : Y ⟶ Spec (.of k))
    [IsVariety k p] [IsProper q] (dy : topologicalKrullDim Y = 1)
    (f : S ⟶ Y) [IsProper f] [IsDominant f] (overK : f ≫ q = p)
    (van : Subsingleton (cohomologyOverField k p (SheafOfModules.unit S.ringCatSheaf) 1))
    (L : Y.Modules) [Stacks.Ample.IsInvertibleModule Y L]
    (rank : 3 ≤ Module.finrank k (globalSectionsOverField k p ((Scheme.Modules.pullback f).obj L))) :
    ∃ (h : S ⟶ AlgebraicGeometry.Proj (polyGrading k 1)) (m : ℕ), h ≫ projToSpecCoeff k 1 = p ∧
      IsIso h.c ∧ 2 ≤ m ∧ Nonempty (((Scheme.Modules.pullback h).obj (twistingSheaf (polyGrading k 1) (m : ℤ))) ≅
        (Scheme.Modules.pullback f).obj L) := by
  obtain ⟨h,a,comp,tri,_,_,_,hc,_⟩ := residualCurveMap_factors_projectiveLine p q dy f overK van
  letI := hc
  let N := (Scheme.Modules.pullback a).obj L
  letI := isInvertible_pullbackObj a L
  let e : (Scheme.Modules.pullback h).obj N ≅ (Scheme.Modules.pullback f).obj L :=
    (Scheme.Modules.pullbackComp h a).app L ≪≫ (Scheme.Modules.pullbackCongr comp).app L
  let P := projToSpecCoeff k 1
  let lin := recognitionRestriction P N h
  have bij : Function.Bijective lin := Scheme.Modules.bijective_pullbackGlobalSection_of_isIso_c h N
  have r := (LinearEquiv.ofBijective lin bij).finrank_eq
  change Module.finrank k (globalSectionsOverField k P N) =
    Module.finrank k (globalSectionsOverField k (h ≫ P) ((Scheme.Modules.pullback h).obj N)) at r
  rw [show h ≫ P = p from tri] at r
  have rN : 3 ≤ Module.finrank k (globalSectionsOverField k P N) := by
    rw [r,finrank_globalSectionsOverField,finrank_cohomologyOverField_eq_of_iso k p e 0,
      ← finrank_globalSectionsOverField]
    exact rank
  obtain ⟨m,hm,⟨tw⟩⟩ := largeTwist N rN
  exact ⟨h,m,tri,hc,hm,⟨(Scheme.Modules.pullback h).mapIso tw.symm ≪≫ e⟩⟩

/-- No complete residual system on an actual integral anticanonical member
can be pulled back by a morphism onto a proper curve. Fixed Cartier multiplicities
are retained. The first member can be singular. -/
theorem anticanonicalMember_excludes_residualCurveMap
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s] (d : topologicalKrullDim X = 3) :
    let A := sheafDual (canonicalBundle s)
    letI invA : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s d
    let cls := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 invA
    Scheme.Modules.IsAmple X A → MMP.Mori.picardNumber s = 1 →
    IsGreatest {r : ℤ | 0 < r ∧ ∃ L : X.picardGroup, X.picardClass A cls = r • L} 1 →
    ∀ (t : A.sections), t.eval (op ⊤) ≠ 0 →
    let S := zeroScheme X A (t.eval (op ⊤))
    let G := (Scheme.Modules.pullback S.subschemeι).obj A
    letI := isInvertible_pullbackObj S.subschemeι A
    ∀ (B : S.subscheme.IdealSheafData) [Stacks.Divisors.IsEffectiveCartierDivisor B],
      fixedCompleteBaseIdeal G ≤ B →
      ∀ {Y : Scheme.{u}} (q : Y ⟶ Spec (.of k)) [IsProper q], topologicalKrullDim Y = 1 →
      ∀ (f : S.subscheme ⟶ Y) [IsDominant f], f ≫ q = S.subschemeι ≫ s →
      ∀ (L : Y.Modules) [Stacks.Ample.IsInvertibleModule Y L],
        ¬ Nonempty (((Scheme.Modules.pullback f).obj L ⊗ Stacks.Divisors.divisorSheaf B) ≅ G) := by
  let A := sheafDual (canonicalBundle s)
  letI invA : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s d
  refine fun amp rho index t nz => ?_
  let S := zeroScheme X A (t.eval (op ⊤))
  let G := (Scheme.Modules.pullback S.subschemeι).obj A
  letI : Stacks.Ample.IsInvertibleModule S.subscheme G := isInvertible_pullbackObj S.subschemeι A
  refine fun B eff base {Y} q properQ dy f dom tri L invL ⟨e⟩ => ?_
  let p := S.subschemeι ≫ s
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  letI : IsIntegral S.subscheme := primitiveAmpleMember_isIntegral s d A amp
    (indexOneAnticanonicalGenerator s d amp rho index) t nz
  letI : IsProper p := properCutProjection s S
  letI : IsVariety k p := { toIsIntegral := inferInstance }
  letI : IsProper (f ≫ q) := tri ▸ (inferInstance : IsProper p)
  letI : IsProper f := IsProper.of_comp f q
  let M := (Scheme.Modules.pullback f).obj L
  letI := isInvertible_pullbackObj f L
  have reg := isRegularSection_of_eval_top_ne_zero A t nz
  have act := (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X A t).2 reg
  have ds := topologicalKrullDim_subscheme_of_isEffectiveCartierDivisor k s S act (d := 2) d
  have both := anticanonicalMember_square_and_irregularity s d A (Iso.refl A) amp t reg ds
  have sq := both.1
  have van := both.2
  have pos := selfIntersectionNumber_pos k p (𝟙 S.subscheme) 2 ds G (isAmple_pullback_of_isFinite S.subschemeι A amp)
  have bij := fixedResidual_sections_bijective M G B base e
  let lin : globalSectionsOverField k p M →ₗ[k] globalSectionsOverField k p G :=
    ((ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appLE ⊤ ⊤ (by simp)).hom).map
      ((SheafOfModules.evaluation S.subscheme.ringCatSheaf (op (⊤ : S.subscheme.Opens))).map
        (fixedResidualMultiply M B ≫ e.hom))).hom
  have rank := (LinearEquiv.ofBijective lin bij).finrank_eq
  change selfIntersectionNumber k p (𝟙 S.subscheme) 2 ds.le G =
    2 * (Module.finrank k (globalSectionsOverField k p G) : ℤ) - 4 at sq
  have many : 3 ≤ Module.finrank k (globalSectionsOverField k p M) := by rw [rank]; omega
  obtain ⟨h,m,overK,hc,hm,⟨pol⟩⟩ := residualCurvePullback_is_pencilPower p q dy f tri van L many
  exact anticanonicalMember_excludes_pencilPower s d amp rho index t nz B h overK hc m hm
    ⟨whiskerRightIso pol (Stacks.Divisors.divisorSheaf B) ≪≫ e⟩

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections (globalSectionsModule baseRingHom)
open Stacks.AlgebraicGeometry.GeneratingSectionsRestrict (pullbackSectionsₗ)
open Stacks.ProjectiveSpace.Cohomology
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open MMP.Threefold.Bridges (systemSection pulledSystem pullTwist)

universe u
namespace FanoThreefolds.PanelE

attribute [local instance] globalSectionsModule recognitionDivisorInvertible MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private noncomputable def residualLinear {k : Type u} [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] {M N : X.Modules} (e : M ⟶ N) : Γ(M,⊤) →ₗ[k] Γ(N,⊤) where
  toFun v := e.app ⊤ v
  map_add' v w := (e.app ⊤).hom.map_add v w
  map_smul' a v := Scheme.Modules.Hom.app_smul e (baseRingHom k X a) v

theorem residualRank_globalSections {k : Type u} [Field k] {Y : Scheme.{u}}
    [Y.Over (Spec (.of k))] (M : Y.Modules) :
    Module.finrank k (globalSectionsOverField k (Y ↘ Spec (.of k)) M) =
      Module.finrank k Γ(M,⊤) := by
  unfold globalSectionsOverField
  rw [appLE_top_top_eq_appTop] <;> rfl

/-- Linear independence of the coordinates of an actual projective map
descends through a factorization of that map over the original field. -/
theorem residualFactor_independent {k : Type u} [Field k] {X Y : Scheme.{u}}
    [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))] {n : ℕ}
    (h : X ⟶ Y) (tri : h ≫ Y ↘ Spec (.of k) = X ↘ Spec (.of k))
    (a : Y ⟶ AlgebraicGeometry.Proj (polyGrading k n))
    (ind : LinearIndependent k (pulledSystem (h ≫ a))) : LinearIndependent k (pulledSystem a) := by
  let L := pullTwist a
  let q := pullbackSectionsₗ k h L tri
  let e := (Scheme.Modules.pullbackComp h a).app (MMP.Threefold.Bridges.twistOne k n)
  let Φ := (residualLinear (k := k) e.hom).comp q
  apply LinearIndependent.of_comp Φ
  have eq : Φ ∘ pulledSystem a = pulledSystem (h ≫ a) := by
    funext i
    exact ConcreteCategory.congr_hom (pullbackGlobalSections_comp_hom h a _)
      (MMP.Threefold.Bridges.formSection ⟨MvPolynomial.X i,MvPolynomial.isHomogeneous_X k i⟩)
  rw [eq]
  exact ind

/-- The projective coordinates of the complete residual system on the
large open are independent whenever its original basis restricts injectively. -/
theorem residualGenerated_coordinates_independent {k : Type u} [Field k] {X Y : Scheme.{u}}
    [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))] {n : ℕ}
    (i : X ⟶ Y) (overK : i ≫ Y ↘ Spec (.of k) = X ↘ Spec (.of k))
    (M : Y.Modules) [Stacks.Ample.IsInvertibleModule Y M] (v : Module.Basis (Fin (n+1)) k Γ(M,⊤))
    (inj : Function.Injective (pullbackGlobalSections i M)) :
    let L := (Scheme.Modules.pullback i).obj M
    letI := isInvertible_pullbackObj i M
    let b (j : Fin (n+1)) := pullbackGlobalSections i M (v j)
    ∀ free : ⨆ c : Fin (n+1) → k, Stacks.NonvanishingOpen.nonvanishingOpen X L (systemSection b c) = ⊤,
      LinearIndependent k (pulledSystem (projectedGeneratedMap (Pi.basisFun k (Fin (n+1))) L (systemSection b) free)) := by
  let L := (Scheme.Modules.pullback i).obj M
  letI := isInvertible_pullbackObj i M
  let b (j : Fin (n+1)) := pullbackGlobalSections i M (v j)
  refine fun free => ?_
  obtain ⟨e,he⟩ := projectedGeneratedTuple_coordinates L b free
  let q := pullbackSectionsₗ k i M overK
  apply LinearIndependent.of_comp (residualLinear (k := k) e.hom)
  have eq : (residualLinear (k := k) e.hom) ∘ pulledSystem
      (projectedGeneratedMap (Pi.basisFun k (Fin (n+1))) L (systemSection b) free) = b := funext he
  rw [eq]
  exact v.linearIndependent.map' q (LinearMap.ker_eq_bot.mpr inj)

/-- A nondegenerate map from the original polynomial projective line to
projective n-space has hyperplane pullback of degree at least n. -/
theorem residualRationalImage_degree {k : Type u} [Field k] {n : ℕ} (positive : 0 < n)
    (a : AlgebraicGeometry.Proj (polyGrading k 1) ⟶ AlgebraicGeometry.Proj (polyGrading k n)) :
    letI : (AlgebraicGeometry.Proj (polyGrading k 1)).Over (Spec (.of k)) := ⟨projToSpecCoeff k 1⟩
    LinearIndependent k (pulledSystem a) →
      ∃ m : ℕ, n ≤ m ∧ Nonempty (pullTwist a ≅ twistingSheaf (polyGrading k 1) (m : ℤ)) := by
  classical
  let P := AlgebraicGeometry.Proj (polyGrading k 1)
  let p := projToSpecCoeff k 1
  letI : P.Over (Spec (.of k)) := ⟨p⟩
  let L := pullTwist a
  letI : Stacks.Ample.IsInvertibleModule _ (MMP.Threefold.Bridges.twistOne k n) :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf _
      (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k n) 1
  letI : Stacks.Ample.IsInvertibleModule P L := isInvertible_pullbackObj a _
  letI : IsProper p := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 1
  intro ind
  letI := moduleFinite_sections_of_isProper p L
  have count : n+1 ≤ Module.finrank k (globalSectionsOverField k p L) := by
    refine (le_of_le_of_eq ?_ (residualRank_globalSections L).symm)
    simpa only [Fintype.card_fin] using ind.fintype_card_le_finrank
  obtain ⟨z,⟨e⟩⟩ := Stacks.PicardUFD.exists_iso_twistingSheaf k L
    ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).2 inferInstance)
  have rank : n+1 ≤ Module.finrank k (twistCohomology k 1 z 0) :=
    count.trans_eq ((finrank_globalSectionsOverField k p L).trans
      ((finrank_cohomologyOverField_eq_of_iso k p e 0).trans
        (cohomologyOverFieldIsoRestrictScalarsCoeffScalar k 1 _ 0).toLinearEquiv.finrank_eq))
  have pos : 0 ≤ z := by
    by_contra! neg
    letI := ModuleCat.subsingleton_of_isZero (isZero_twistCohomology_zero_of_neg k neg)
    rw [Module.finrank_zero_of_subsingleton] at rank
    omega
  let m := z.toNat
  have cast : (m : ℤ) = z := Int.toNat_of_nonneg pos
  refine ⟨m,?_,⟨cast.symm ▸ e⟩⟩
  rw [← cast] at rank
  rw [(twistCohomologyIsoHomogeneous k 1 m (Int.natCast_nonneg _)).toLinearEquiv.finrank_eq,
    MvPolynomial.finrank_homogeneousSubmodule,Fintype.card_fin] at rank
  have eq : (2 + m - 1).choose m = m+1 := by
    rw [show 2+m-1 = m+1 by omega,Nat.choose_succ_self_right]
  simp only [Int.toNat_natCast,show 1+1 = 2 from rfl,eq] at rank
  omega

/-- At least two independent restricted coordinates exclude a zero-dimensional
proper integral image over the algebraically closed ground field. -/
theorem residualImage_positive_dimension {k : Type u} [Field k] [IsAlgClosed k] {Y : Scheme.{u}}
    [Y.Over (Spec (.of k))] [IsProper (Y ↘ Spec (.of k))] [IsIntegral Y]
    {n : ℕ} (positive : 0 < n) (a : Y ⟶ AlgebraicGeometry.Proj (polyGrading k n))
    (ind : LinearIndependent k (pulledSystem a)) : ¬ topologicalKrullDim Y ≤ 0 := by
  intro zero
  let q := Y ↘ Spec (.of k)
  let L := pullTwist a
  letI : Stacks.Ample.IsInvertibleModule _ (MMP.Threefold.Bridges.twistOne k n) :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf _
      (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k n) 1
  letI : Stacks.Ample.IsInvertibleModule Y L := isInvertible_pullbackObj a _
  letI : DiscreteTopology Y :=
    Stacks.AlgebraicGeometry.ComponentDegrees.discreteTopology_of_isProper_of_topologicalKrullDim_le_zero k q zero
  letI : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).2 inferInstance
  obtain ⟨e⟩ := Stacks.SheafOfModules.nonempty_iso_unit_of_discreteTopology Y L
  have rank := (finrank_globalSectionsOverField k q L).trans
    ((finrank_cohomologyOverField_eq_of_iso k q e 0).trans (recognitionConstantRank q))
  have many : n+1 ≤ Module.finrank k (globalSectionsOverField k q L) := by
    letI := moduleFinite_sections_of_isProper q L
    refine (le_of_le_of_eq ?_ (residualRank_globalSections L).symm)
    simpa only [Fintype.card_fin] using ind.fintype_card_le_finrank
  omega

end FanoThreefolds.PanelE

end

section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Stacks.ResolutionOfSurfaces
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u
namespace FanoThreefolds.PanelE

private theorem smoothFinitePresentation {X Y : Scheme.{u}} (s : X ⟶ Y) [Smooth s] :
    LocallyOfFinitePresentation s := inferInstance

/-- On a smooth projective surface, the actual H¹(O) stays zero through
a given sequence of point blowups. The composite is surjective. -/
theorem residualResolution_preserves_hOne {k : Type u} [Field k] [IsAlgClosed k]
    {S : Scheme.{u}} (p : S ⟶ Spec (.of k)) (geom : DelPezzo.IsSmoothProjectiveIntegralSurface p)
    (zero : Subsingleton (cohomologyOverField k p (SheafOfModules.unit S.ringCatSheaf) 1))
    {T : Set S} {W : Scheme.{u}} {b : W ⟶ S} (chain : PointBlowupChain S T W b) :
    Surjective b ∧ Subsingleton (cohomologyOverField k (b ≫ p) (SheafOfModules.unit W.ringCatSheaf) 1) := by
  induction chain with
  | refl => simpa only [Category.id_comp] using And.intro (inferInstance : Surjective (𝟙 S)) zero
  | @step Y f prev y hy _ ih =>
    have prevGeo := DelPezzo.smoothProjectiveIntegralSurface_of_pointBlowupChain p geom prev
    let q := f ≫ p
    letI : IsProjectiveVariety k q := prevGeo.1
    letI : Smooth q := prevGeo.2.1
    letI : LocallyOfFiniteType q := prevGeo.1.toIsVariety.toLocallyOfFiniteType
    letI : LocallyOfFinitePresentation q := smoothFinitePresentation q
    letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian q
    let I := Scheme.IdealSheafData.vanishingIdeal (⟨{y},hy⟩ : Closeds Y)
    obtain ⟨_,proper,bir,_⟩ := MMP.Threefold.Resolution.blowUp_singleton_smooth_isProper_isBirational_exceptional_selfIntersection
      prevGeo.1.toIsVariety ((MMP.Mori.isSmoothScheme_iff q).2 prevGeo.2.1) prevGeo.2.2 hy
    letI : IsProper (blowUpToBase I) := proper
    letI : IsDominant (blowUpToBase I) := bir.isDominant
    letI : Surjective f := ih.1
    refine ⟨inferInstanceAs (Surjective (blowUpToBase I ≫ f)),?_⟩
    rw [Category.assoc]
    apply (subsingleton_firstCohomologyAsBaseModule_iff (blowUp I) (blowUpToBase I ≫ q)).2
    exact isZeroFirstStructureSheafCohomology_blowUp_of_isRegularLocalRing y hy
      ((isRegular_of_smooth_over_field q).isRegularLocalRing_stalk y)
      (MMP.Mori.SurfaceAux.ringKrullDim_stalk_eq_two q prevGeo.1.toIsVariety prevGeo.2.2 y hy)
      ((subsingleton_firstCohomologyAsBaseModule_iff Y q).1 ih.2)

/-- A dominant rational map from a smooth projective surface of irregularity zero
to a proper curve resolves to a connected pencil over the original projective
line. The resolution agrees with the *given* partial map over its entire domain.
No condition on plurigenera, or rationality of the source, is used. -/
theorem residualRationalCurveMap_resolves_to_projectiveLine {k : Type u} [Field k] [IsAlgClosed k]
    {S Y : Scheme.{u}} [S.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    (surface : DelPezzo.IsSmoothProjectiveIntegralSurface (S ↘ Spec (.of k)))
    (van : Subsingleton (cohomologyOverField k (S ↘ Spec (.of k)) (SheafOfModules.unit S.ringCatSheaf) 1))
    [IsProper (Y ↘ Spec (.of k))] (dy : topologicalKrullDim Y = 1)
    (f : S.PartialMap Y) [f.IsOver (Spec (.of k))] [IsDominant f.hom] :
    ∃ (Z : Scheme.{u}) (b : Z ⟶ S) (h : Z ⟶ AlgebraicGeometry.Proj (polyGrading k 1))
      (a : AlgebraicGeometry.Proj (polyGrading k 1) ⟶ Y),
      PointBlowupChain S ((f.domain : Set S)ᶜ) Z b ∧
      DelPezzo.IsSmoothProjectiveIntegralSurface (b ≫ S ↘ Spec (.of k)) ∧
      h ≫ projToSpecCoeff k 1 = b ≫ S ↘ Spec (.of k) ∧ a ≫ Y ↘ Spec (.of k) = projToSpecCoeff k 1 ∧
      IsProper h ∧ Surjective h ∧ IsIso h.c ∧ IsFinite a ∧
      pullback.fst b f.domain.ι ≫ h ≫ a = pullback.snd b f.domain.ι ≫ f.hom := by
  let p := S ↘ Spec (.of k)
  let q := Y ↘ Spec (.of k)
  letI : IsProjectiveVariety k p := surface.1
  letI : Smooth p := surface.2.1
  letI : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian p
  letI : CompactSpace S := QuasiCompact.compactSpace_of_compactSpace p
  letI : IsNoetherian S := {}
  obtain ⟨Z,b,g,chain,overK,agree⟩ := exists_pointBlowupChain_resolving_partialMap_of_dim_two
    (S := Spec (.of k)) (isRegular_of_smooth_over_field p).isRegularLocalRing_stalk surface.2.2 f
  have resolved := DelPezzo.smoothProjectiveIntegralSurface_of_pointBlowupChain p surface chain
  obtain ⟨surB,zero⟩ := residualResolution_preserves_hOne p surface van chain
  letI : Surjective b := surB
  letI : IsProjectiveVariety k (b ≫ p) := resolved.1
  letI : IsProper (g ≫ q) := overK ▸ (inferInstance : IsProper (b ≫ p))
  letI : IsProper g := IsProper.of_comp g q
  letI : IsDominant (pullback.fst b f.domain.ι ≫ g) :=
    agree ▸ (inferInstance : IsDominant (pullback.snd b f.domain.ι ≫ f.hom))
  letI : IsDominant g := IsDominant.of_comp (pullback.fst b f.domain.ι) g
  obtain ⟨h,a,fac,triH,triA,properH,surH,isoH,finiteA⟩ :=
    residualCurveMap_factors_projectiveLine (b ≫ p) q dy g overK zero
  exact ⟨Z,b,h,a,chain,resolved,triH,triA,properH,surH,isoH,finiteA,fac ▸ agree⟩
end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.ResolutionOfSurfaces
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u
namespace FanoThreefolds.PanelE

/-- A tower of blowups with centres outside an open is an isomorphism over that open. -/
theorem residualResolution_iso_over_domain {S Z : Scheme.{u}} (U : S.Opens) {b : Z ⟶ S}
    (chain : PointBlowupChain S ((U : Set S)ᶜ) Z b) : IsIso (pullback.snd b U.ι) := by
  suffices hi : IsIso (b ∣_ U) by
    rw [← pullbackRestrictIsoRestrict_hom_morphismRestrict]
    infer_instance
  induction chain with
  | refl => infer_instance
  | @step W g prev w closed outside ih =>
    let I := Scheme.IdealSheafData.vanishingIdeal (⟨{w},closed⟩ : Closeds W)
    have disjoint : ((g ⁻¹ᵁ U : W.Opens) : Set W) ⊆ ((I.support : Set W)ᶜ) := by
      intro y hy
      change y ∉ ((Scheme.IdealSheafData.vanishingIdeal (⟨{w},closed⟩ : Closeds W)).support : Set W)
      rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
      exact fun h => outside ((Set.mem_singleton_iff.mp h) ▸ hy)
    have blowIso : IsIso (blowUpToBase I ∣_ g ⁻¹ᵁ U) :=
      isIso_blowUpToBase_restrict_of_subset_compl_support I (g ⁻¹ᵁ U) disjoint
    change IsIso ((blowUpToBase I ≫ g) ∣_ U)
    rw [morphismRestrict_comp]
    exact IsIso.comp_isIso' (f := blowUpToBase I ∣_ g ⁻¹ᵁ U) (h := g ∣_ U) blowIso ih

/-- The rational pencil obtained on the resolution factors the given map on
its *whole original domain* through the projective line over the ground field. -/
theorem residualPartialCurveMap_factors_on_domain {k : Type u} [Field k] [IsAlgClosed k]
    {S Y : Scheme.{u}} [S.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    (surface : DelPezzo.IsSmoothProjectiveIntegralSurface (S ↘ Spec (.of k)))
    (van : Subsingleton (cohomologyOverField k (S ↘ Spec (.of k)) (SheafOfModules.unit S.ringCatSheaf) 1))
    [IsProper (Y ↘ Spec (.of k))] (dy : topologicalKrullDim Y = 1)
    (f : S.PartialMap Y) [f.IsOver (Spec (.of k))] [IsDominant f.hom] :
    ∃ (h : f.domain.toScheme ⟶ AlgebraicGeometry.Proj (polyGrading k 1))
      (a : AlgebraicGeometry.Proj (polyGrading k 1) ⟶ Y),
      h ≫ a = f.hom ∧ h ≫ projToSpecCoeff k 1 = f.domain.ι ≫ S ↘ Spec (.of k) ∧
      a ≫ Y ↘ Spec (.of k) = projToSpecCoeff k 1 ∧ IsFinite a := by
  obtain ⟨Z,b,g,a,chain,_,overG,overA,_,_,_,finite,agree⟩ :=
    residualRationalCurveMap_resolves_to_projectiveLine surface van dy f
  let r := pullback.snd b f.domain.ι
  let l := pullback.fst b f.domain.ι
  letI : IsIso r := residualResolution_iso_over_domain f.domain chain
  refine ⟨inv r ≫ l ≫ g,a,?_,?_,overA,finite⟩
  · rw [Category.assoc,Category.assoc,show l ≫ g ≫ a = r ≫ f.hom from agree,IsIso.inv_hom_id_assoc]
  · rw [Category.assoc,Category.assoc,overG,← Category.assoc l,show l ≫ b = r ≫ f.domain.ι from pullback.condition,
      Category.assoc,IsIso.inv_hom_id_assoc]

end FanoThreefolds.PanelE

end

section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.NonvanishingOpen (nonvanishingOpen)
open Stacks.Ample (tensorPowModule)

universe u
namespace FanoThreefolds.PanelE

attribute [local instance] recognitionDivisorInvertible
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

/-- On a normal variety the actual pullback on all global sections of a line
is bijective after removing a closed subset of codimension at least two. -/
theorem residualBigOpen_sections {k : Type u} [Field k] {S : Scheme.{u}} (p : S ⟶ Spec (.of k))
    [IsVariety k p] [IsProper p] [IsNormal S] (U : S.Opens)
    (big : ∀ x : S, x ∉ U → (2 : ℕ∞) ≤ codimension (IrreducibleCloseds.closureSingleton x))
    (N : S.Modules) [Stacks.Ample.IsInvertibleModule S N] :
    Function.Bijective (pullbackGlobalSections U.ι N) := by
  letI : IsIntegral S := (inferInstance : IsVariety k p).toIsIntegral
  letI : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian p
  letI : N.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k p N
  have unit := Stacks.FundamentalGroup.DepthCoherence.isIso_unit_of_isReflexive U N
    (isReflexive_of_isInvertible S N) (two_le_depth_stalk_of_notMem_of_two_le_codimension U big)
  letI := unit
  unfold pullbackGlobalSections
  apply ConcreteCategory.bijective_of_isIso

/-- A rational pencil on a regular variety determines an actual line on the
original scheme. If the supplied polarization restricts to its m-th power on
the open, that identification extends to an isomorphism of lines on the whole
scheme. All sections of the extended line restrict bijectively. -/
theorem residualPencil_extends_line_and_power {k : Type u} [Field k] {S : Scheme.{u}}
    (p : S ⟶ Spec (.of k)) [IsVariety k p] [IsProper p] (regular : IsRegular S) (U : S.Opens)
    (big : ∀ x : S, x ∉ U → (2 : ℕ∞) ≤ codimension (IrreducibleCloseds.closureSingleton x))
    (h : U.toScheme ⟶ AlgebraicGeometry.Proj (polyGrading k 1)) (m : ℤ)
    (M : S.Modules) [Stacks.Ample.IsInvertibleModule S M]
    (pol : (Scheme.Modules.pullback h).obj (twistingSheaf (polyGrading k 1) m) ≅ (Scheme.Modules.pullback U.ι).obj M) :
    ∃ (N : S.Modules) (inv : Stacks.Ample.IsInvertibleModule S N),
      letI := inv
      Nonempty ((Scheme.Modules.pullback h).obj (twistingSheaf (polyGrading k 1) 1) ≅
        (Scheme.Modules.pullback U.ι).obj N) ∧
      Nonempty (tensorPowModule S N m ≅ M) ∧ Function.Bijective (pullbackGlobalSections U.ι N) := by
  letI : IsIntegral S := (inferInstance : IsVariety k p).toIsIntegral
  letI : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian p
  letI : IsNormal S := isNormal_of_isRegular S regular
  let T : (AlgebraicGeometry.Proj (polyGrading k 1)).Modules := twistingSheaf (polyGrading k 1) (1 : ℤ)
  letI : Stacks.Ample.IsInvertibleModule _ T :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf _
      (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 1) 1
  let F := (Scheme.Modules.pullback h).obj T
  letI := isInvertible_pullbackObj h T
  obtain ⟨N,invN,⟨e⟩⟩ := exists_isInvertible_pullback_iso_of_isLocallyNoetherian U F (fun x _ => by
    letI := regular.isRegularLocalRing_stalk x
    exact IsRegularLocalRing.uniqueFactorizationMonoid _)
  letI : Stacks.Ample.IsInvertibleModule S N := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ N).1 invN
  let Nu := (Scheme.Modules.pullback U.ι).obj N
  letI := isInvertible_pullbackObj U.ι N
  let power := tensorPowModule S N m
  letI : Stacks.Ample.IsInvertibleModule S power := Stacks.Ample.isInvertibleModule_tensorPowModule S N m
  let comp : (Scheme.Modules.pullback U.ι).obj power ≅ (Scheme.Modules.pullback U.ι).obj M :=
    Stacks.AlgebraicGeometry.HyperplaneTwistSequence.pullbackTensorPowModuleIntIso U.ι N m ≪≫
      (PanelB.polynomialPullbackTwistPower h Nu e m).symm ≪≫ pol
  refine ⟨N,inferInstance,⟨e⟩,?_,residualBigOpen_sections p U big N⟩
  exact nonempty_iso_of_nonempty_restrict_iso U (two_le_depth_stalk_of_notMem_of_two_le_codimension U big)
    power M (SheafOfModules.isCoherent_of_isInvertible k p power) (isReflexive_of_isInvertible S power)
    (SheafOfModules.isCoherent_of_isInvertible k p M) (isReflexive_of_isInvertible S M)
    ⟨(Scheme.Modules.restrictFunctorIsoPullback U.ι).app power ≪≫ comp ≪≫
      ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app M).symm⟩

private theorem residualTwoCuts_square_pos {k : Type u} [Field k] {S : Scheme.{u}}
    (p : S ⟶ Spec (.of k)) [IsProper p] (ds : topologicalKrullDim S = 2)
    (N : S.Modules) [Stacks.Ample.IsInvertibleModule S N]
    (C : S.IdealSheafData) [Stacks.Divisors.IsEffectiveCartierDivisor C]
    (Z : C.subscheme.IdealSheafData) [Stacks.Divisors.IsEffectiveCartierDivisor Z]
    (point : Z.subscheme) (first : N ≅ Stacks.Divisors.invertibleSheaf C)
    (second : (Scheme.Modules.pullback C.subschemeι).obj N ≅ Stacks.Divisors.invertibleSheaf Z) :
    0 < selfIntersectionNumber k p (𝟙 S) 2 ds.le N := by
  have dc : topologicalKrullDim C.subscheme ≤ 1 :=
    topologicalKrullDim_subscheme_le_of_isEffectiveCartierDivisor_of_isProper k p (𝟙 S) 1 ds.le C
  have bound : topologicalKrullDim Z.subscheme ≤ 0 :=
    topologicalKrullDim_subscheme_le_of_isEffectiveCartierDivisor_of_isProper k p C.subschemeι 0 dc Z
  have dz : topologicalKrullDim Z.subscheme = 0 :=
    le_antisymm bound (Order.krullDim_nonneg_iff.mpr ⟨IrreducibleCloseds.closureSingleton point⟩)
  have cut := intersectionNumber_eq_of_isEffectiveCartierDivisor k p (𝟙 S) 1 ds.le
    (fun _ => N) C dc ((Scheme.Modules.pullbackId S).app N ≪≫ first)
  simp only [Category.comp_id] at cut
  change selfIntersectionNumber k p (𝟙 S) 2 ds.le N =
    intersectionNumber k p C.subschemeι 1 dc (fun _ => N) at cut
  have restrict := intersectionNumber_eq_of_isEffectiveCartierDivisor k p C.subschemeι 0 dc
    (fun _ => N) Z bound second
  have pos := intersectionNumber_pos k p (Z.subschemeι ≫ C.subschemeι) 0 dz
    (fun _ => N) (fun j => Fin.elim0 j)
  exact pos.trans_eq (cut.trans restrict).symm

/-- A pencil on a smooth proper surface, free in codimension one and of
nonpositive square, has no base points. A common point gives a nonempty
zero-dimensional proper intersection whose true intersection number is positive. -/
theorem residualPencil_generates_of_nonpositive_square {k : Type u} [Field k] {S : Scheme.{u}}
    (p : S ⟶ Spec (.of k)) [IsProper p] [Smooth p] [IsIntegral S] (ds : topologicalKrullDim S = 2)
    (N : S.Modules) [Stacks.Ample.IsInvertibleModule S N] (z : N.sections) (reg : IsRegularSection _ _ z)
    (b : Γ(N,⊤)) (square : selfIntersectionNumber k p (𝟙 S) 2 ds.le N ≤ 0)
    (big : ∀ x : S, codimension (IrreducibleCloseds.closureSingleton x) = 1 →
      x ∈ nonvanishingOpen S N (z.eval (op ⊤)) ∨ x ∈ nonvanishingOpen S N b) :
    nonvanishingOpen S N (z.eval (op ⊤)) ⊔ nonvanishingOpen S N b = ⊤ := by
  classical
  let a := z.eval (op ⊤)
  let C := zeroScheme S N a
  let i := C.subschemeι
  letI : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian p
  letI cartC : Stacks.Divisors.IsEffectiveCartierDivisor C :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection S N z).2 reg
  let G := (Scheme.Modules.pullback i).obj N
  letI := isInvertible_pullbackObj i N
  let w := Stacks.SheafOfModules.sectionsOfTop G (pullbackGlobalSections i N b)
  have regW : IsRegularSection _ _ w := fixedRegularPullback_of_avoids_generic p C cartC N b (fun y hy => by
    refine (big (i y) (fixedCartier_component_generic_codimension C cartC y hy)).resolve_left ?_
    exact fun live => (mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme N a (i y)).1 live y.2)
  let Z := zeroScheme C.subscheme G (w.eval (op ⊤))
  letI cartZ : Stacks.Divisors.IsEffectiveCartierDivisor Z :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection C.subscheme G w).2 regW
  have hZ : Z = (zeroScheme S N b).comap i := by
    dsimp only [Z,w]
    rw [Stacks.SheafOfModules.sectionsOfTop_eval_top]
    exact Stacks.Divisors.zeroScheme_pullback i N b
  apply eq_top_iff.mpr
  intro x _
  change x ∈ nonvanishingOpen S N a ∨ x ∈ nonvanishingOpen S N b
  by_contra! both
  have hx : x ∈ C.supportSet := by
    by_contra no
    exact both.1 ((mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme N a x).2 no)
  have hb : x ∈ (zeroScheme S N b).supportSet := by
    by_contra no
    exact both.2 ((mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme N b x).2 no)
  let y : C.subscheme := ⟨x,hx⟩
  have hy : y ∈ (Z.support : Set C.subscheme) := by
    rw [hZ,Scheme.IdealSheafData.support_comap]
    exact hb
  exact (not_lt_of_ge square) (residualTwoCuts_square_pos p ds N C Z ⟨y,hy⟩
    (invertibleSheafIsoZeroSchemeOfIsRegularSection N z reg)
    (invertibleSheafIsoZeroSchemeOfIsRegularSection G w regW))

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections (globalSectionsModule morphismOfGeneratingSections)
open Stacks.NonvanishingOpen (nonvanishingOpen)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open MMP.Threefold.Bridges (systemSection pullTwist pulledSystem)

universe u
namespace FanoThreefolds.PanelE

attribute [local instance] globalSectionsModule recognitionDivisorInvertible MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

private theorem smallDimension (v : WithBot ℕ∞) (pos : ¬ v ≤ 0) (lt : v < 2) : v = 1 := by
  induction v using WithBot.recBotCoe with
  | bot => exact (pos bot_le).elim
  | coe v =>
    induction v using ENat.recTopCoe with
    | top => norm_num at lt
    | coe n =>
      have hp : ¬ n ≤ 0 := by exact_mod_cast pos
      have hl : n < 2 := ENat.natCast_lt_natCast.mp
        (WithBot.coe_lt_coe.mp (show ((n : ℕ∞) : WithBot ℕ∞) < ((2 : ℕ∞) : WithBot ℕ∞) from lt))
      obtain rfl : n = 1 := by omega
      rfl

/-- Dominance descends through the first arrow of a composite when the second
arrow has discrete fibres and both source and intermediate scheme are integral. -/
private theorem dominantBeforeFinite {T P Y : Scheme.{u}} [IsIntegral T] [IsIntegral P] [IsIntegral Y]
    (h : T ⟶ P) (a : P ⟶ Y) [IsFinite a] [IsDominant (h ≫ a)] : IsDominant h := by
  letI : IsDominant a := IsDominant.of_comp h a
  have eq : genericPoint P = h (genericPoint T) :=
    (a.isDiscrete_preimage_singleton (genericPoint Y)).eq_of_specializes
      ((genericPoint_spec P).specializes (Set.mem_univ _))
      (genericPoint_eq_of_isDominant a) (genericPoint_eq_of_isDominant (h ≫ a))
  constructor
  intro x
  exact closure_mono (Set.singleton_subset_iff.mpr (show genericPoint P ∈ Set.range h from
    ⟨genericPoint T,eq.symm⟩)) ((genericPoint_spec P).symm ▸ Set.mem_univ x)

/-- If the actual complete residual system on the large open has at most
one-dimensional image, its polarization is pulled back from a rational pencil
of degree at least the projective dimension of that system. -/
theorem residualCompleteSystem_oneDimensional_pencil {k : Type u} [Field k] [IsAlgClosed k]
    {S : Scheme.{u}} [S.Over (Spec (.of k))]
    (surface : DelPezzo.IsSmoothProjectiveIntegralSurface (S ↘ Spec (.of k)))
    (van : Subsingleton (cohomologyOverField k (S ↘ Spec (.of k)) (SheafOfModules.unit S.ringCatSheaf) 1))
    (U : S.Opens) (live : (U : Set S).Nonempty)
    (big : ∀ x : S, x ∉ U → (2 : ℕ∞) ≤ codimension (IrreducibleCloseds.closureSingleton x))
    (M : S.Modules) [Stacks.Ample.IsInvertibleModule S M] {n : ℕ} (hn : 2 ≤ n)
    (v : Module.Basis (Fin (n+1)) k Γ(M,⊤)) :
    letI : U.toScheme.Over (Spec (.of k)) := ⟨U.ι ≫ S ↘ Spec (.of k)⟩
    let L := (Scheme.Modules.pullback U.ι).obj M
    letI := isInvertible_pullbackObj U.ι M
    let b (i : Fin (n+1)) := pullbackGlobalSections U.ι M (v i)
    ∀ free : ⨆ c : Fin (n+1) → k, nonvanishingOpen U.toScheme L (systemSection b c) = ⊤,
      topologicalKrullDim (Set.range (morphismOfGeneratingSections k (Fin (n+1) → k) L (systemSection b) free)) < 2 →
      ∃ (h : U.toScheme ⟶ AlgebraicGeometry.Proj (polyGrading k 1)) (m : ℕ), IsDominant h ∧
        h ≫ projToSpecCoeff k 1 = U.ι ≫ S ↘ Spec (.of k) ∧ n ≤ m ∧
        Nonempty ((Scheme.Modules.pullback h).obj (twistingSheaf (polyGrading k 1) (m : ℤ)) ≅ L) := by
  classical
  let p := S ↘ Spec (.of k)
  letI : IsProjectiveVariety k p := surface.1
  letI : Smooth p := surface.2.1
  letI : IsIntegral S := (inferInstance : IsVariety k p).toIsIntegral
  letI : IsNormal S := isNormal_of_isRegular S (isRegular_of_smooth_over_field p)
  letI : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian p
  letI : CompactSpace S := QuasiCompact.compactSpace_of_compactSpace p
  letI : IsNoetherian S := {}
  letI : NoetherianSpace U.toScheme := NoetherianSpace.set (U : Set S)
  letI : U.toScheme.Over (Spec (.of k)) := ⟨U.ι ≫ p⟩
  letI : Nonempty U.toScheme := ⟨⟨_,live.choose_spec⟩⟩
  letI : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  letI : IsVariety k (U.toScheme ↘ Spec (.of k)) :=
    (show IsVariety k (U.ι ≫ p) from { toIsIntegral := inferInstance })
  let L := (Scheme.Modules.pullback U.ι).obj M
  letI := isInvertible_pullbackObj U.ι M
  let b (i : Fin (n+1)) := pullbackGlobalSections U.ι M (v i)
  refine fun free small => ?_
  let basis := Pi.basisFun k (Fin (n+1))
  let φ := morphismOfGeneratingSections k (Fin (n+1) → k) L (systemSection b) free
  let j := projectedGeneratedMap basis L (systemSection b) free
  let T := MMP.Threefold.Bridges.twistOne k n
  let P := AlgebraicGeometry.Proj (polyGrading k n)
  let pP := projToSpecCoeff k n
  letI : IsProper pP := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k n
  have jover : j ≫ pP = U.toScheme ↘ Spec (.of k) := by
    change j ≫ projToSpecCoeff k n = _
    rw [Stacks.ProjectiveCohomology.projToSpecCoeff_eq_projModelToSpec]
    exact projectedGeneratedMap_over basis L (systemSection b) free
  letI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian pP
  letI : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace pP
  letI : IsNoetherian P := {}
  letI : IsLocallyNoetherian U.toScheme := LocallyOfFiniteType.isLocallyNoetherian (U.toScheme ↘ Spec (.of k))
  letI : CompactSpace U.toScheme := QuasiCompact.compactSpace_of_compactSpace (U.toScheme ↘ Spec (.of k))
  letI : IsNoetherian U.toScheme := {}
  letI : LocallyOfFiniteType j := by
    apply LocallyOfFiniteType.of_comp (f := j) (g := pP)
    rw [jover]
    infer_instance
  let i := j.imageι
  let f := j.toImage
  let q := i ≫ pP
  letI : j.image.Over (Spec (.of k)) := ⟨q⟩
  letI : IsClosedImmersion i := inferInstanceAs (IsClosedImmersion j.ker.subschemeι)
  letI : IsProper q := inferInstanceAs (IsProper (i ≫ pP))
  letI : IsProper (j.image ↘ Spec (.of k)) := inferInstanceAs (IsProper q)
  letI : IsIntegral j.image := Stacks.Chow.isIntegral_image j
  letI : IsDominant f := inferInstanceAs (IsDominant j.toImage)
  have fac : f ≫ i = j := j.toImage_imageι
  have fover : f ≫ q = U.ι ≫ p := (Category.assoc f i pP).symm.trans ((congrArg (· ≫ pP) fac).trans jover)
  have ind : LinearIndependent k (pulledSystem j) := residualGenerated_coordinates_independent U.ι rfl M v
    (residualBigOpen_sections p U big M).injective free
  have indI := residualFactor_independent f fover i (fac.symm ▸ ind)
  have dy : topologicalKrullDim j.image = 1 := by
    apply smallDimension _ (residualImage_positive_dimension (by omega : 0 < n) i indI)
    have ri : Set.range i = closure (Set.range j) := j.ker.range_subschemeι.trans j.support_ker
    have dimI := topologicalKrullDim_range_eq i
    rw [← dimI,ri]
    have d := residualClosureImageDimension pP j
    apply lt_of_le_of_lt d
    let e := projectiveSpaceOfModuleIsoProjMvPolynomial basis
    change topologicalKrullDim (Set.range ((e.hom : _ → _) ∘ (φ : _ → _))) < 2
    rw [Set.range_comp]
    have eq := (e.hom.homeomorph.image (Set.range φ)).isHomeomorph.topologicalKrullDim_eq _
    exact eq ▸ (show topologicalKrullDim (Set.range φ) < 2 from small)
  let part : S.PartialMap j.image := ⟨U,U.isOpen.dense live,f⟩
  letI : part.IsOver (Spec (.of k)) := ⟨fover⟩
  letI : IsDominant part.hom := inferInstanceAs (IsDominant f)
  obtain ⟨h,a,facH,hK,_,finite⟩ := residualPartialCurveMap_factors_on_domain surface van dy part
  letI : IsFinite a := finite
  change h ≫ a = f at facH
  let J := AlgebraicGeometry.Proj (polyGrading k 1)
  letI : J.Over (Spec (.of k)) := ⟨projToSpecCoeff k 1⟩
  letI : IsIntegral J := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 1
  letI : IsDominant (h ≫ a) := facH.symm ▸ (inferInstanceAs (IsDominant f))
  have ht : h ≫ a ≫ i = j := (Category.assoc h a i).symm.trans ((congrArg (· ≫ i) facH).trans fac)
  have indA := residualFactor_independent h hK (a ≫ i) (ht.symm ▸ ind)
  obtain ⟨m,large,⟨tw⟩⟩ := residualRationalImage_degree (by omega : 0 < n) (a ≫ i) indA
  obtain ⟨polar,_⟩ := projectedGeneratedTuple_coordinates L b free
  exact ⟨h,m,dominantBeforeFinite h a,hK,large,⟨(Scheme.Modules.pullback h).mapIso tw.symm ≪≫
    (Scheme.Modules.pullbackComp h (a ≫ i)).app T ≪≫ (Scheme.Modules.pullbackCongr ht).app T ≪≫ polar⟩⟩

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Stacks.NonvanishingOpen (nonvanishingOpen)
open scoped Stacks.ModuleStalk Stacks.FinGenFromCover

universe u
namespace FanoThreefolds.PanelE

attribute [local instance] recognitionDivisorInvertible
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The two specified generators of a line on the large open extend across
the isolated points to a pair generating the same line on the original
smooth surface, provided that the actual self-intersection is nonpositive. -/
theorem residualPencil_lifts_generating_pair {k : Type u} [Field k] {S : Scheme.{u}}
    (p : S ⟶ Spec (.of k)) [IsProper p] [Smooth p] [IsIntegral S]
    (ds : topologicalKrullDim S = 2) (U : S.Opens) (nonempty : (U : Set S).Nonempty)
    (big : ∀ x : S, x ∉ U → (2 : ℕ∞) ≤ codimension (IrreducibleCloseds.closureSingleton x))
    (N : S.Modules) [Stacks.Ample.IsInvertibleModule S N]
    (square : selfIntersectionNumber k p (𝟙 S) 2 ds.le N ≤ 0) :
    let L := (Scheme.Modules.pullback U.ι).obj N
    letI := isInvertible_pullbackObj U.ι N
    ∀ w : Fin 2 → Γ(L,⊤), (∀ x : U.toScheme, ∃ j, x ∈ nonvanishingOpen U.toScheme L (w j)) →
      ∃ v : Fin 2 → Γ(N,⊤), (∀ j, pullbackGlobalSections U.ι N (v j) = w j) ∧
        Stacks.ProjectiveFromSections.GeneratesStalks v := by
  classical
  let L := (Scheme.Modules.pullback U.ι).obj N
  letI := isInvertible_pullbackObj U.ι N
  refine fun w cover => ?_
  letI : IsVariety k p := { toIsIntegral := inferInstance }
  letI : IsNormal S := isNormal_of_isRegular S (isRegular_of_smooth_over_field p)
  have sur := (residualBigOpen_sections p U big N).surjective
  choose v hv using fun j => sur (w j)
  have original (x : S) (hx : x ∈ U) : ∃ j, x ∈ nonvanishingOpen S N (v j) := by
    let y : U.toScheme := ⟨x,hx⟩
    obtain ⟨j,hy⟩ := cover y
    have pull := Stacks.AlgebraicGeometry.GeneratingSectionsRestrict.nonvanishingOpen_pullbackGlobalSections
      U.ι N (v j)
    refine ⟨j,?_⟩
    have atY : y ∈ nonvanishingOpen U.toScheme L (pullbackGlobalSections U.ι N (v j)) :=
      (congrArg (fun z : Γ(L,⊤) => y ∈ nonvanishingOpen U.toScheme L z) (hv j)).mpr hy
    exact (congrArg (fun V : U.toScheme.Opens => y ∈ V) pull).mp atY
  have pair (x : S) (hx : x ∈ U) :
      x ∈ nonvanishingOpen S N (v 0) ∨ x ∈ nonvanishingOpen S N (v 1) := by
    obtain ⟨j,hj⟩ := original x hx
    fin_cases j <;> first | exact Or.inl hj | exact Or.inr hj
  have codim (x : S) (one : codimension (IrreducibleCloseds.closureSingleton x) = 1) :
      x ∈ nonvanishingOpen S N (v 0) ∨ x ∈ nonvanishingOpen S N (v 1) := by
    apply pair
    by_contra h
    have bad := big x h
    rw [one] at bad
    exact (by decide : ¬ (2 : ℕ∞) ≤ 1) bad
  have promote (a b : Γ(N,⊤)) (nz : a ≠ 0)
      (det : ∀ x : S, codimension (IrreducibleCloseds.closureSingleton x) = 1 →
        x ∈ nonvanishingOpen S N a ∨ x ∈ nonvanishingOpen S N b) :
      nonvanishingOpen S N a ⊔ nonvanishingOpen S N b = ⊤ := by
    let z := Stacks.SheafOfModules.sectionsOfTop N a
    have ev : z.eval (op ⊤) = a := Stacks.SheafOfModules.sectionsOfTop_eval_top N a
    have reg := isRegularSection_of_eval_top_ne_zero N z (ev.trans_ne nz)
    have det' : ∀ x : S, codimension (IrreducibleCloseds.closureSingleton x) = 1 →
        x ∈ nonvanishingOpen S N (z.eval (op ⊤)) ∨ x ∈ nonvanishingOpen S N b := by
      simpa only [ev] using det
    simpa only [ev] using residualPencil_generates_of_nonpositive_square p ds N z reg b square det'
  have all : nonvanishingOpen S N (v 0) ⊔ nonvanishingOpen S N (v 1) = ⊤ := by
    by_cases nz : v 0 ≠ 0
    · exact promote _ _ nz codim
    · have z : v 0 = 0 := not_not.mp nz
      have nz' : v 1 ≠ 0 := by
        intro z'
        obtain ⟨x,hx⟩ := nonempty
        have none (j : Fin 2) (eqv : v j = 0) : x ∉ nonvanishingOpen S N (v j) := by
          change x ∉ Stacks.Ample.nonvanishingLocus N (v j)
          rw [eqv,Stacks.Ample.nonvanishingLocus_zero]
          exact Set.notMem_empty _
        exact (pair x hx).elim (none 0 z) (none 1 z')
      exact (sup_comm _ _).trans (promote _ _ nz' (fun x hx => (codim x hx).symm))
  refine ⟨v,hv,?_⟩
  refine Stacks.StalkwiseGeneration.generatesStalks_of_span_eq_top (M := N) v fun x => ?_
  have hx : x ∈ nonvanishingOpen S N (v 0) ⊔ nonvanishingOpen S N (v 1) :=
    all.symm ▸ (show x ∈ (⊤ : S.Opens) from trivial)
  have two : x ∈ nonvanishingOpen S N (v 0) ∨ x ∈ nonvanishingOpen S N (v 1) := hx
  obtain ⟨j,hj⟩ : ∃ j : Fin 2, x ∈ nonvanishingOpen S N (v j) :=
    two.elim (fun z => ⟨0,z⟩) (fun z => ⟨1,z⟩)
  have span := Stacks.FinGenFromCover.span_eq_top_of_mem_nonvanishingLocus N
    (fun _ : PUnit.{u+1} => v j) (i := PUnit.unit) hj
  refine eq_top_iff.mpr fun w _ => ?_
  exact Submodule.span_mono (fun _ hz => by obtain ⟨_,rfl⟩ := hz; exact ⟨j,rfl⟩)
    (span.ge Submodule.mem_top)

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.ProjectiveFromSections Stacks.ProjectiveSpaceModuli
open Stacks.AmpleProjectiveImmersion (projectiveSpaceTwistingSheaf)
open Stacks.NonvanishingOpen (nonvanishingOpen)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.AlgebraicGeometry.ProjBaseChange (polynomialComparison)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)

universe u
namespace FanoThreefolds.PanelE

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] recognitionDivisorInvertible MvPolynomial.gradedAlgebra

private theorem residualRelativePencil_extends {k : Type u} [Field k] {S : Scheme.{u}}
    (p : S ⟶ Spec (.of k)) [IsProper p] [Smooth p] [IsIntegral S]
    (ds : topologicalKrullDim S = 2) (U : S.Opens) (nonempty : (U : Set S).Nonempty)
    (big : ∀ x : S, x ∉ U → (2 : ℕ∞) ≤ codimension (IrreducibleCloseds.closureSingleton x))
    (N : S.Modules) [Stacks.Ample.IsInvertibleModule S N]
    (square : selfIntersectionNumber k p (𝟙 S) 2 ds.le N ≤ 0)
    (h : U.toScheme ⟶ projectiveSpaceOver 1 (Spec (.of k)))
    (tri : h ≫ Stacks.Tag01VT.projectiveSpaceHom 1 (Spec (.of k)) = U.ι ≫ p)
    (e : (Scheme.Modules.pullback h).obj (projectiveSpaceTwistingSheaf 1 (Spec (.of k))) ≅
        (Scheme.Modules.pullback U.ι).obj N) :
    ∃ g : S ⟶ projectiveSpaceOver 1 (Spec (.of k)),
      U.ι ≫ g = h ∧ g ≫ Stacks.Tag01VT.projectiveSpaceHom 1 (Spec (.of k)) = p ∧
      Nonempty ((Scheme.Modules.pullback g).obj (projectiveSpaceTwistingSheaf 1 (Spec (.of k))) ≅ N) := by
  classical
  let T := Spec (.of k)
  let M := projectiveSpaceTwistingSheaf 1 T
  let L := (Scheme.Modules.pullback U.ι).obj N
  letI := isInvertible_pullbackObj U.ι N
  let τ := pullbackTuple h (universalTupleOver 1 T)
  let w : Fin 2 → Γ(L, ⊤) := fun j => e.hom.app ⊤ (τ.coord j)
  have cover (x : U.toScheme) : ∃ j, x ∈ nonvanishingOpen U.toScheme L (w j) := by
    obtain ⟨j,hx⟩ := exists_mem_nvCover_of_generatesStalks τ.coord τ.generates x
    exact ⟨j,(Stacks.Ample.nonvanishingLocus_congr e (τ.coord j)).ge hx⟩
  obtain ⟨v,hv,gens⟩ := residualPencil_lifts_generating_pair p ds U nonempty big N square w cover
  let v' : Fin 2 → Γ(L,⊤) := fun j => pullbackGlobalSections U.ι N (v j)
  have gens' : GeneratesStalks v' := (pullbackTuple U.ι (GeneratingTuple.mk' N v gens)).generates
  let g := toProjectiveSpaceOver v gens p
  have eqh : h = toProjectiveSpaceOver v' gens' (U.ι ≫ p) :=
    (eq_toProjectiveSpaceOver_iff v' gens' (U.ι ≫ p) h).2 ⟨tri,e,fun j => (hv j).symm⟩
  have sq : U.ι ≫ p = (U.ι ≫ p) ≫ 𝟙 T := (Category.comp_id _).symm
  have restrictG : toProjectiveSpaceOver v' gens' (U.ι ≫ p) = U.ι ≫ g := by
    let f := toProjectiveSpaceOver v' gens' (U.ι ≫ p)
    have natural : f ≫ AlgebraicGeometry.projectiveSpaceOverMap 1 (𝟙 T) = U.ι ≫ g :=
      comp_toProjectiveSpaceOver v gens p sq gens'
    exact ((Category.comp_id f).symm.trans
      (congrArg (f ≫ ·) (AlgebraicGeometry.projectiveSpaceOverMap_id 1 T).symm)).trans natural
  obtain ⟨pol,_⟩ := exists_iso_pullback_toProjectiveSpaceOver v gens p
  exact ⟨g,(eqh.trans restrictG).symm,toProjectiveSpaceOver_fst v gens p,⟨pol⟩⟩

/-- A pencil on the original large open of the surface extends as a morphism
to the polynomial projective line over the original field, with its
polarization and its restriction to the entire given open. -/
theorem residualPencil_extends_original_morphism {k : Type u} [Field k] {S : Scheme.{u}}
    (p : S ⟶ Spec (.of k)) [IsProper p] [Smooth p] [IsIntegral S]
    (ds : topologicalKrullDim S = 2) (U : S.Opens) (nonempty : (U : Set S).Nonempty)
    (big : ∀ x : S, x ∉ U → (2 : ℕ∞) ≤ codimension (IrreducibleCloseds.closureSingleton x))
    (N : S.Modules) [Stacks.Ample.IsInvertibleModule S N]
    (square : selfIntersectionNumber k p (𝟙 S) 2 ds.le N ≤ 0)
    (h : U.toScheme ⟶ AlgebraicGeometry.Proj (polyGrading k 1)) (tri : h ≫ projToSpecCoeff k 1 = U.ι ≫ p)
    (e : (Scheme.Modules.pullback h).obj (twistingSheaf (polyGrading k 1) 1) ≅
        (Scheme.Modules.pullback U.ι).obj N) :
    ∃ g : S ⟶ AlgebraicGeometry.Proj (polyGrading k 1), U.ι ≫ g = h ∧ g ≫ projToSpecCoeff k 1 = p ∧
      Nonempty ((Scheme.Modules.pullback g).obj (twistingSheaf (polyGrading k 1) 1) ≅ N) := by
  let c := (polynomialComparison k 1).iso
  let T := Spec (.of k)
  let M := projectiveSpaceTwistingSheaf 1 T
  let L := twistingSheaf (polyGrading k 1) 1
  let cmp : (Scheme.Modules.pullback c.inv).obj M ≅ L :=
    (Scheme.Modules.pullbackCongr (Stacks.ProjectiveCohomology.polynomialComparison_iso_inv k 1)).app _ ≪≫
      Stacks.ProjectiveCohomology.pullbackProjModelIsoHomTwistOverIso k 1 1
  have relTri : (h ≫ c.inv) ≫ Stacks.Tag01VT.projectiveSpaceHom 1 T = U.ι ≫ p := by
    have coordinates : c.hom ≫ projToSpecCoeff k 1 = Stacks.Tag01VT.projectiveSpaceHom 1 T :=
      Stacks.ProjectiveSpaceChartRatio.polynomialComparison_iso_hom_comp_projToSpecCoeff k 1
    calc
      (h ≫ c.inv) ≫ Stacks.Tag01VT.projectiveSpaceHom 1 T =
        (h ≫ c.inv) ≫ (c.hom ≫ projToSpecCoeff k 1) := congrArg ((h ≫ c.inv) ≫ ·) coordinates.symm
      _ = h ≫ projToSpecCoeff k 1 := by simp only [Category.assoc,Iso.inv_hom_id_assoc]
      _ = U.ι ≫ p := tri
  let ep : (Scheme.Modules.pullback (h ≫ c.inv)).obj M ≅ (Scheme.Modules.pullback U.ι).obj N :=
    ((Scheme.Modules.pullbackComp h c.inv).app M).symm ≪≫ (Scheme.Modules.pullback h).mapIso cmp ≪≫ e
  obtain ⟨gR,comparison,overBase,⟨pol⟩⟩ :=
    residualRelativePencil_extends p ds U nonempty big N square (h ≫ c.inv) relTri ep
  let g := gR ≫ c.hom
  have fac : g ≫ c.inv = gR := by simp [g]
  have restrictG : U.ι ≫ g = h := by
    change U.ι ≫ gR ≫ c.hom = h
    rw [← Category.assoc,comparison,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  have structureG : g ≫ projToSpecCoeff k 1 = p := (Category.assoc _ _ _).trans
    ((congrArg (gR ≫ ·) (Stacks.ProjectiveSpaceChartRatio.polynomialComparison_iso_hom_comp_projToSpecCoeff k 1)).trans overBase)
  exact ⟨g,restrictG,structureG,⟨(Scheme.Modules.pullback g).mapIso cmp.symm ≪≫
    (Scheme.Modules.pullbackComp g c.inv).app M ≪≫ (Scheme.Modules.pullbackCongr fac).app M ≪≫ pol⟩⟩

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace
open Stacks.NonvanishingOpen (nonvanishingOpen)
open Stacks.Ample (tensorPowModule)
universe u
namespace FanoThreefolds.PanelE

attribute [local instance] recognitionDivisorInvertible
@[instance_reducible] noncomputable local instance (S : Scheme.{u}) : MonoidalCategory S.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal S.sheaf.obj S.ringCatSheaf.property
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

/-- A linear system on a proper integral surface with no fixed curve has
nonnegative degree on every integral curve, including singular curves. -/
theorem residual_no_fixed_curve_has_nonnegative_degree
    {k : Type u} [Field k] {S : Scheme.{u}} [IsIntegral S] (p : S ⟶ Spec (.of k)) [IsProper p]
    (ds : topologicalKrullDim S = 2) (M : S.Modules) [Stacks.Ample.IsInvertibleModule S M]
    (avoid : ∀ x : S, codimension (IrreducibleCloseds.closureSingleton x) = 1 →
      ∃ a : Γ(M,⊤), x ∈ nonvanishingOpen S M a) :
    ∀ P : S.IdealSheafData, IsIntegral P.subscheme → ∀ d : topologicalKrullDim P.subscheme = 1,
      0 ≤ intersectionNumber k p P.subschemeι 1 d.le (fun _ => M) := by
  intro P intP d
  letI := intP
  let i := P.subschemeι
  let x := i (genericPoint P.subscheme)
  have spec : IsGenericPoint x (Set.range i.base) := by
    simpa only [Set.image_univ,i.isClosedEmbedding.isClosed_range.closure_eq] using
      (genericPoint_spec P.subscheme).image i.continuous
  have eq := topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk k S p x
  rw [← topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k S p x,ds,
    ← topologicalKrullDim_closure_singleton_eq_trdeg k S p x,spec.def,topologicalKrullDim_range_eq i,d] at eq
  have localDim : ringKrullDim (S.presheaf.stalk x) = 1 :=
    (ENat.WithBot.natCast_add_cancel (c := 1)).mp (show (1 : WithBot ℕ∞) + _ = 1 + 1 from eq.symm)
  obtain ⟨a,nonvan⟩ := avoid x ((ringKrullDim_stalk_eq_one_iff_codimension_closureSingleton_eq_one x).1 localDim)
  have nz := fixedRestriction_ne_zero_of_generic P M a nonvan
  let L := (Scheme.Modules.pullback i).obj M
  letI := isInvertible_pullbackObj i M
  let b := Stacks.SheafOfModules.sectionsOfTop L (pullbackGlobalSections i M a)
  rw [intersectionNumber_one_eq_invertibleCurveDegree k p i d.le M]
  exact invertibleCurveDegree_nonneg_of_eval_top_ne_zero k (i ≫ p) d.le L b
    ((Stacks.SheafOfModules.sectionsOfTop_eval_top L _).trans_ne nz)

/-- If an ample surface line differs from a residual m-th power by a fixed
effective divisor and its square is at most 2m−2, the pencil root has nonpositive
square. The only condition on the residual system is absence of a fixed curve. -/
theorem residualPencilRoot_nonpositive_square {k : Type u} [Field k] {S : Scheme.{u}} [IsIntegral S]
    (p : S ⟶ Spec (.of k)) [IsProper p] (ds : topologicalKrullDim S = 2) (m : ℕ) (many : 2 ≤ m)
    (G M N : S.Modules) [gi : Stacks.Ample.IsInvertibleModule S G] [mi : Stacks.Ample.IsInvertibleModule S M]
    [ni : Stacks.Ample.IsInvertibleModule S N] (amp : Scheme.Modules.IsAmple S G)
    (B : S.IdealSheafData) [Stacks.Divisors.IsEffectiveCartierDivisor B]
    (fixed : M ⊗ Stacks.Divisors.divisorSheaf B ≅ G) (power : tensorPowModule S N (m : ℤ) ≅ M)
    (avoid : ∀ x : S, codimension (IrreducibleCloseds.closureSingleton x) = 1 →
      ∃ a : Γ(M,⊤), x ∈ nonvanishingOpen S M a)
    (bound : selfIntersectionNumber k p (𝟙 S) 2 ds.le G ≤ 2 * (m : ℤ) - 2) :
    selfIntersectionNumber k p (𝟙 S) 2 ds.le N ≤ 0 := by
  let pair := picardIntersection k p (𝟙 S) 2 ds.le
  have eval (L : S.Modules) [i : Stacks.Ample.IsInvertibleModule S L] :
      pair (fun _ => S.picardClass L i) = selfIntersectionNumber k p (𝟙 S) 2 ds.le L :=
    picardIntersection_picardClass k p (𝟙 S) 2 ds.le (fun _ => L)
  have monotone : selfIntersectionNumber k p (𝟙 S) 2 ds.le M ≤ selfIntersectionNumber k p (𝟙 S) 2 ds.le G := by
    by_cases support : (B.support : Set S).Nonempty
    · exact (residual_square_lt_of_effective_difference p ds G M amp B support fixed
        (residual_no_fixed_curve_has_nonnegative_degree p ds M avoid)).le
    · have top : B = ⊤ := (Scheme.IdealSheafData.support_eq_bot_iff B).1
        (SetLike.coe_injective (Set.not_nonempty_iff_eq_empty.mp support))
      have cls : S.picardClass M mi + Stacks.Divisors.picardClass B = S.picardClass G gi :=
        (Stacks.SheafOfModules.picardClass_schemeTensor S M (Stacks.Divisors.divisorSheaf B) mi _).symm.trans
          ((S.picardClass_eq_iff _ _ _ _).2 ⟨fixed⟩)
      rw [Stacks.Divisors.picardClass_congr top,Stacks.Divisors.picardClass_top,add_zero] at cls
      rw [← eval M,← eval G,cls]
  have mul : S.picardClass M mi = (m : ℤ) • S.picardClass N ni :=
    ((S.picardClass_eq_iff _ _ _ _).2 ⟨power.symm⟩).trans (PanelB.DegreeBound.amplePower_picardClass N m)
  have scale : selfIntersectionNumber k p (𝟙 S) 2 ds.le M =
      (m : ℤ)^2 * selfIntersectionNumber k p (𝟙 S) 2 ds.le N := by
    rw [← eval M,← eval N,mul]
    simpa using pair.map_smul_univ (fun _ => (m : ℤ)) (fun _ => S.picardClass N ni)
  have upper := monotone.trans bound
  rw [scale] at upper
  by_contra! pos
  have lower := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ selfIntersectionNumber k p (𝟙 S) 2 ds.le N by omega)
    (sq_nonneg (m : ℤ))
  nlinarith [sq_nonneg ((m : ℤ)-1)]

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections (globalSectionsModule)
open Stacks.NonvanishingOpen (nonvanishingOpen)
open Stacks.Ample (tensorPowModule)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)

universe u
namespace FanoThreefolds.PanelE

attribute [local instance] globalSectionsModule recognitionDivisorInvertible MvPolynomial.gradedAlgebra
@[instance_reducible] noncomputable local instance regFirstTensor (S : Scheme.{u}) : MonoidalCategory S.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal S.sheaf.obj S.ringCatSheaf.property
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

private theorem regularFirst_rank {k : Type u} [Field k] {S : Scheme.{u}} [S.Over (Spec (.of k))]
    {M G : S.Modules} (f : M ⟶ G) (bij : Function.Bijective (f.app ⊤))
    {n : ℕ} (v : Module.Basis (Fin (n+1)) k Γ(M,⊤)) :
    Module.finrank k (globalSectionsOverField k (S ↘ Spec (.of k)) G) = n+1 := by
  let p := S ↘ Spec (.of k)
  let r : globalSectionsOverField k p M →ₗ[k] globalSectionsOverField k p G :=
    ((ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appLE ⊤ ⊤ (by simp)).hom).map
      ((SheafOfModules.evaluation S.ringCatSheaf (op (⊤ : S.Opens))).map f)).hom
  have equal := (LinearEquiv.ofBijective r bij).finrank_eq
  apply equal.symm.trans
  apply (residualRank_globalSections M).trans
  simpa only [Fintype.card_fin] using (Module.finrank_eq_card_basis v)

/-- One regular member of the original complete anticanonical system suffices
for all original sections to generate the anticanonical bundle at every stalk. -/
theorem anticanonicalGeneration_of_oneRegularFirstMember
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s] (d : topologicalKrullDim X = 3) :
    let A := sheafDual (canonicalBundle s)
    letI invA : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s d
    let cls := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 invA
    Scheme.Modules.IsAmple X A → MMP.Mori.picardNumber s = 1 →
    IsGreatest {r : ℤ | 0 < r ∧ ∃ l : X.picardGroup, X.picardClass A cls = r • l} 1 →
    (∃ t : A.sections, t.eval (op ⊤) ≠ 0 ∧ IsRegular (zeroScheme X A (t.eval (op ⊤))).subscheme) →
    Stacks.ProjectiveFromSections.GeneratesStalks (id : Γ(A,⊤) → Γ(A,⊤)) := by
  classical
  let A := sheafDual (canonicalBundle s)
  letI invA : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s d
  refine fun amp rho idx first => ?_
  obtain ⟨t,nz,regular⟩ := first
  by_contra fail
  let D := zeroScheme X A (t.eval (op ⊤))
  let S := D.subscheme
  let p := D.subschemeι ≫ s
  let G := (Scheme.Modules.pullback D.subschemeι).obj A
  letI : S.Over (Spec (.of k)) := ⟨p⟩
  letI : Stacks.Ample.IsInvertibleModule S G := isInvertible_pullbackObj D.subschemeι A
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  letI : IsIntegral S := primitiveAmpleMember_isIntegral s d A amp (indexOneAnticanonicalGenerator s d amp rho idx) t nz
  letI : IsProper p := properCutProjection s D
  letI : IsVariety k p := { toIsIntegral := inferInstance }
  letI : Smooth p := smooth_of_isRegular_over_perfectField p regular
  have reg := isRegularSection_of_eval_top_ne_zero A t nz
  have cart := (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X A t).2 reg
  have ds : topologicalKrullDim S = 2 := topologicalKrullDim_subscheme_of_isEffectiveCartierDivisor k s D cart d
  have proj : IsProjectiveVariety k p := by
    obtain ⟨a,z,closed,triangle⟩ := (inferInstance : IsProjectiveVariety k s).isProjective
    letI : IsClosedImmersion z := closed
    exact (isProjectiveVariety_iff k p).2 ⟨inferInstance, a, D.subschemeι ≫ z, inferInstance,
      (Category.assoc _ _ _).trans (congrArg (D.subschemeι ≫ ·) triangle)⟩
  have surface : DelPezzo.IsSmoothProjectiveIntegralSurface p := ⟨proj,inferInstance,ds⟩
  obtain ⟨sq,van⟩ := anticanonicalMember_square_and_irregularity s d A (Iso.refl A) amp t reg ds
  obtain ⟨B,eff,M,invM,e,base,bij,n,hn,v,nonempty,_,big,free,small⟩ :=
    anticanonicalFailure_residualImage_lt_two s d amp rho idx fail t nz regular
  letI : Stacks.Divisors.IsEffectiveCartierDivisor B := eff
  letI : Stacks.Ample.IsInvertibleModule S M := invM
  let U := ⨆ a : Γ(M,⊤), nonvanishingOpen S M a
  letI : U.toScheme.Over (Spec (.of k)) := ⟨U.ι ≫ p⟩
  obtain ⟨h,m,dom,hK,large,⟨polOnU⟩⟩ :=
    residualCompleteSystem_oneDimensional_pencil surface van U nonempty big M hn v free small
  letI : IsDominant h := dom
  obtain ⟨N,ni,⟨lineU⟩,⟨power⟩,_⟩ :=
    residualPencil_extends_line_and_power p regular U big h (m : ℤ) M polOnU
  letI : Stacks.Ample.IsInvertibleModule S N := ni
  have avoid (x : S) (one : codimension (IrreducibleCloseds.closureSingleton x) = 1) :
      ∃ a : Γ(M,⊤), x ∈ nonvanishingOpen S M a := by
    apply Opens.mem_iSup.mp (show x ∈ U from ?_)
    by_contra missing
    have contra := big x missing
    rw [one] at contra
    exact (by decide : ¬ (2 : ℕ∞) ≤ 1) contra
  have count := regularFirst_rank (fixedResidualMultiply M B ≫ e.hom) bij v
  change selfIntersectionNumber k p (𝟙 S) 2 ds.le G =
    2 * (Module.finrank k (globalSectionsOverField k p G) : ℤ) - 4 at sq
  change Module.finrank k (globalSectionsOverField k p G) = n+1 at count
  rw [count] at sq
  have upper : selfIntersectionNumber k p (𝟙 S) 2 ds.le G ≤ 2*(m:ℤ)-2 := by omega
  have nonpos := residualPencilRoot_nonpositive_square p ds m (hn.trans large) G M N
    (isAmple_pullback_of_isFinite D.subschemeι A amp) B e power avoid upper
  obtain ⟨g,restrictG,gK,⟨lineG⟩⟩ := residualPencil_extends_original_morphism p ds U nonempty big N nonpos h hK lineU
  letI : IsDominant (U.ι ≫ g) := restrictG.symm ▸ dom
  letI : IsDominant g := IsDominant.of_comp U.ι g
  let L : (AlgebraicGeometry.Proj (polyGrading k 1)).Modules := twistingSheaf (polyGrading k 1) (m:ℤ)
  letI : Stacks.Ample.IsInvertibleModule (AlgebraicGeometry.Proj (polyGrading k 1)) L :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf _
      (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 1) (m:ℤ)
  letI : IsProper (projToSpecCoeff k 1) := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 1
  have dimLine : topologicalKrullDim (AlgebraicGeometry.Proj (polyGrading k 1)) = 1 :=
    (Stacks.ProjectiveSpace.topologicalKrullDim_proj k (Fin 2)).trans (by norm_num)
  exact anticanonicalMember_excludes_residualCurveMap s d amp rho idx t nz B base
    (projToSpecCoeff k 1) dimLine g gK L
    ⟨whiskerRightIso (PanelB.polynomialPullbackTwistPower g N lineG (m:ℤ) ≪≫ power)
      (Stacks.Divisors.divisorSheaf B) ≪≫ e⟩

end FanoThreefolds.PanelE

end

