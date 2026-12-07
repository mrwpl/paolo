import FanoThreefolds.PanelEGenusFiveTarget
import FanoThreefolds.PanelGRegularCutProof
import FanoThreefolds.PanelEGenusFourModel
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.RegularImmersion.KoszulRegularSmoothCover
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.RegularImmersion.NoetherianRegularKoszul
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.RegularImmersion.Composition
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.RegularImmersion.SmoothTargetPermanence
import StacksFrontier.AlgebraicGeometry.Divisors.RegularImmersion.RelativeFlatness
import StacksFrontier.AlgebraicGeometry.Morphisms.CohenMacaulay.LocalRing
import StacksFrontier.RingTheory.CohenMacaulay.Witnesses
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.ProjectiveIntersection

section

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelG.RegularCut

universe u
namespace FanoThreefolds.PanelE.GenusFive
attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] cutBaseInvertible cutTwistInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
variable {k : Type u} [Field k]

abbrev quadricList (a b c : polyGrading k 6 2) : Fin 3 → polyGrading k 6 2 :=
  ![a,b,c]

theorem tripleIdeal_as_sup (a b c : polyGrading k 6 2) :
    tripleIdeal a b c = ⨆ i, equationIdeal (quadricList a b c i) := by
  let h := fun i => equationIdeal (quadricList a b c i)
  refine le_antisymm (sup_le (sup_le (le_iSup h (0 : Fin 3)) (le_iSup h 1)) (le_iSup h 2)) ?_
  apply iSup_le
  intro i
  fin_cases i
  · exact le_sup_left.trans le_sup_left
  · exact le_sup_right.trans le_sup_left
  · exact le_sup_right

/-- The three original equations cut an actual Cartier tower, including
when either of the two intermediate complete intersections is singular. -/
theorem modelTower {X : Scheme.{u}} (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 6))
    [IsClosedImmersion j] (a b c : polyGrading k 6 2) (reg : RegularTriple a b c)
    (ker : j.ker = tripleIdeal a b c) :
    CutTower k 6 j [⟨2,a⟩, ⟨2,b⟩, ⟨2,c⟩] :=
  projectiveCutTower (fun _ : Fin 3 => 2) (quadricList a b c) j reg
    (ker.trans (tripleIdeal_as_sup a b c))

/-- Adjunction on the supplied smooth threefold and the integral hyperplane
cube use the same ordered regular equations in the original projective space. -/
theorem modelCanonicalCube {X : Scheme.{u}} (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 6))
    [IsClosedImmersion j] [SmoothOfRelativeDimension 3 (j ≫ projToSpecCoeff k 6)]
    (a b c : polyGrading k 6 2) (reg : RegularTriple a b c) (ker : j.ker = tripleIdeal a b c) :
    Nonempty (canonicalBundle (j ≫ projToSpecCoeff k 6) ≅ cutTwist j (-1)) ∧
      ∃ hd : topologicalKrullDim X ≤ 3, selfIntersectionNumber k (j ≫ projToSpecCoeff k 6)
        (𝟙 X) 3 hd (cutTwist j 1) = 8 := by
  let d := fun _ : Fin 3 => 2
  obtain ⟨⟨w⟩,hd,cube⟩ := completeIntersectionThreefold 3 d (quadricList a b c) j
    (fun _ => by decide) reg (ker.trans (tripleIdeal_as_sup a b c))
  have deg : (∑ i, (d i : ℤ)) - (((3 : ℕ) : ℤ) + 4) = -1 := by decide
  have vol : (∏ i, (d i : ℤ)) = 8 := by decide
  exact ⟨⟨w ≪≫ eqToIso (congrArg (cutTwist j) deg)⟩,hd,cube.trans vol⟩

end FanoThreefolds.PanelE.GenusFive

end

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.ProjectiveSpace.Cohomology
open FanoThreefolds.PanelG.RegularCut

universe u
namespace FanoThreefolds.PanelE.GenusFive
attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] cutBaseInvertible cutTwistInvertible
@[instance_reducible] noncomputable local instance cohomTensor (X : Scheme.{u}) : MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property
variable {k : Type u} [Field k] {N : ℕ}

noncomputable abbrev cutCohom (X : Scheme.{u}) (q : ℕ) :=
  (Stacks.Cohomology.sectionsFunctor X ⊤).rightDerived q

private theorem zeroAlongClosed {X D : Scheme.{u}} (i : D ⟶ X) [IsClosedImmersion i]
    (A : D.Modules) (q : ℕ) (h : IsZero ((cutCohom X q).obj ((Scheme.Modules.pushforward i).obj A))) :
    IsZero ((cutCohom D q).obj A) := by
  have z := h.of_iso (Stacks.Cohomology.ClosedImmersion.cohomologyObjIsoPushforward i A q).symm
  have subs := ModuleCat.subsingleton_of_isZero z
  exact @ModuleCat.isZero_of_subsingleton _ _ _ subs

/-- Intermediate cohomology of every twist, and degree-zero cohomology of every
negative twist, vanish down the original regular sequence. -/
theorem towerVanish {X : Scheme.{u}} {j : X ⟶ AlgebraicGeometry.Proj (polyGrading k N)}
    {ls : List (Form k N)} (t : CutTower k N j ls) (n : ℤ) (q : ℕ)
    (below : ls.length + q < N) (neg : q = 0 → n < 0) :
    IsZero ((cutCohom X q).obj (cutTwist j n)) := by
  induction t generalizing n q with
  | nil =>
    let P := AlgebraicGeometry.Proj (polyGrading k N)
    let T : P.Modules := twistingSheaf (polyGrading k N) n
    have h := isZero_rightDerived_sections_twistingSheaf k N q n (isZero_twistCohomology k N n q (by
      simp only [List.length_nil,Nat.zero_add] at below
      omega))
    exact h.of_iso ((cutCohom P q).mapIso ((Scheme.Modules.pullbackId P).app T))
  | @snoc X j xs prev f reg ih =>
    let A := cutTwist j (n-(f.1 : ℤ))
    let L := cutTwist j (f.1 : ℤ)
    let B := cutTwist j n
    let D := cutIdeal j f
    let i := D.subschemeι
    let β : A ⊗ L ≅ B := cutTwistProduct j _ _ n (by omega)
    let F := cutCohom X q
    simp only [List.length_append,List.length_cons,List.length_nil] at below
    have hB := ih n q (by omega) neg
    have hA := ih (n-(f.1 : ℤ)) (q+1) (by omega) (by omega)
    obtain ⟨w,exactS⟩ := shortExact_zeroScheme_twist_of_isRegularSection X L (cutSection j f) reg A
    have zero := Stacks.Cohomology.RightDerivedDelta.isZero_rightDerived_X₃ exactS
      (Stacks.Cohomology.sectionsFunctor X ⊤) q (hB.of_iso (F.mapIso β)) hA
    have z := zeroAlongClosed i _ q zero
    let e := (Scheme.Modules.pullback i).mapIso β ≪≫
      (Scheme.Modules.pullbackComp i j).app (twistingSheaf (polyGrading k N) n)
    exact z.of_iso ((cutCohom D.subscheme q).mapIso e.symm)
  | @overIso X Y j b xs prev e tri ih =>
    let L := cutTwist j n
    let unit := (Scheme.Modules.pullbackPushforwardAdjunction e.hom).unit.app L
    letI : IsIso unit := Stacks.AlgebraicGeometry.RelativeProjChain.isIso_pullbackPushforwardAdjunction_unit_app e.hom L
    have h := (ih n q below neg).of_iso ((cutCohom X q).mapIso (asIso unit).symm)
    have z := zeroAlongClosed e.hom ((Scheme.Modules.pullback e.hom).obj L) q h
    let T := twistingSheaf (polyGrading k N) n
    let p := (Scheme.Modules.pullbackComp e.hom j).app T ≪≫ (Scheme.Modules.pullbackCongr tri).app T
    exact z.of_iso ((cutCohom Y q).mapIso p.symm)

theorem restrictionViaIso {X Y : Scheme.{u}} (j : X ⟶ Y) {L M : Y.Modules} (e : L ≅ M)
    (old : Function.Bijective (pullbackGlobalSections j L)) :
    Function.Bijective (pullbackGlobalSections j M) := by
  let p := (Scheme.Modules.pullback j).mapIso e
  have up : Function.Bijective (e.hom.app ⊤) :=
    ⟨Function.LeftInverse.injective (Scheme.Modules.app_inv_app e ⊤),
      Function.RightInverse.surjective (Scheme.Modules.app_inv_app e.symm ⊤)⟩
  have down : Function.Bijective (p.hom.app ⊤) :=
    ⟨Function.LeftInverse.injective (Scheme.Modules.app_inv_app p ⊤),
      Function.RightInverse.surjective (Scheme.Modules.app_inv_app p.symm ⊤)⟩
  constructor
  · intro x y eq
    obtain ⟨a,rfl⟩ := up.2 x
    obtain ⟨b,rfl⟩ := up.2 y
    rw [pullbackGlobalSections_natural j e.hom a,pullbackGlobalSections_natural j e.hom b] at eq
    exact congrArg (e.hom.app ⊤) (old.1 (down.1 eq))
  · intro y
    obtain ⟨z,rfl⟩ := down.2 y
    obtain ⟨x,rfl⟩ := old.2 z
    exact ⟨e.hom.app ⊤ x,pullbackGlobalSections_natural j e.hom x⟩

theorem restrictionComp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (L : Z.Modules)
    (hg : Function.Bijective (pullbackGlobalSections g L))
    (hf : Function.Bijective (pullbackGlobalSections f ((Scheme.Modules.pullback g).obj L))) :
    Function.Bijective (pullbackGlobalSections (f ≫ g) L) := by
  let e := (Scheme.Modules.pullbackComp f g).app L
  rw [← pullbackGlobalSections_comp_hom f g L]
  exact (show Function.Bijective (e.hom.app ⊤) from
    ⟨Function.LeftInverse.injective (Scheme.Modules.app_inv_app e ⊤),
      Function.RightInverse.surjective (Scheme.Modules.app_inv_app e.symm ⊤)⟩).comp (hf.comp hg)

/-- Before the least defining degree the sections of the ambient projective
space restrict bijectively, for every positive-dimensional complete intersection. -/
theorem towerSections {X : Scheme.{u}} {j : X ⟶ AlgebraicGeometry.Proj (polyGrading k N)}
    {ls : List (Form k N)} (t : CutTower k N j ls) (room : ls.length < N)
    (n : ℤ) (low : ∀ f ∈ ls, n < (f.1 : ℤ)) :
    Function.Bijective (pullbackGlobalSections j (twistingSheaf (polyGrading k N) n)) := by
  induction t with
  | nil =>
    let P := AlgebraicGeometry.Proj (polyGrading k N)
    let L : P.Modules := twistingSheaf (polyGrading k N) n
    letI := Stacks.AlgebraicGeometry.RelativeProjChain.isIso_pullbackPushforwardAdjunction_unit_app (𝟙 P) L
    exact Stacks.Algebraization.bijective_pullbackGlobalSections_of_isIso_unit (𝟙 P) L
  | @overIso X Y j b xs prev e tr ih =>
    subst b
    letI := Stacks.AlgebraicGeometry.RelativeProjChain.isIso_pullbackPushforwardAdjunction_unit_app e.hom (cutTwist j n)
    exact restrictionComp e.hom j _ (ih room low)
      (Stacks.Algebraization.bijective_pullbackGlobalSections_of_isIso_unit _ _)
  | @snoc X j xs prev f reg ih =>
    have hi : n < (f.1 : ℤ) := low f (by simp)
    simp only [List.length_append,List.length_cons,List.length_nil] at room
    let T := twistingSheaf (polyGrading k N) n
    let L := cutTwist j (f.1 : ℤ)
    let A := cutTwist j (n-(f.1 : ℤ))
    let D := cutIdeal j f
    let p := j ≫ projToSpecCoeff k N
    have hz (q : ℕ) (small : q ≤ 1) : IsZero (cohomologyOverField k p A q) :=
      (ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appLE ⊤ ⊤ (by simp)).hom).map_isZero
        (towerVanish prev _ q (by omega) (by omega))
    have step := quadrics_regularCut_restriction p L (cutSection j f) reg A (hz 0 (by decide)) (hz 1 (by decide))
    exact restrictionComp D.subschemeι j T (ih (by omega) (fun a ha => low a (by simp [ha])))
      (restrictionViaIso D.subschemeι (cutTwistProduct j _ _ n (by omega)) step)

theorem modelSections {X : Scheme.{u}} (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 6))
    [IsClosedImmersion j] (a b c : polyGrading k 6 2) (reg : RegularTriple a b c)
    (ker : j.ker = tripleIdeal a b c) (n : ℤ) (small : n ≤ 1) :
    Function.Bijective (pullbackGlobalSections j (twistingSheaf (polyGrading k 6) n)) := by
  apply towerSections (modelTower j a b c reg ker) (by change 3 < 6; decide)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl <;> change n < 2 <;> omega

end FanoThreefolds.PanelE.GenusFive

end

section

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.AlgebraicGeometry.ProjBaseChange (polynomialComparison)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.ProjectiveSpace.Cohomology
open FanoThreefolds.PanelG.RegularCut

universe u
namespace FanoThreefolds.PanelE.GenusFive
attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] cutBaseInvertible cutTwistInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
attribute [local instance] quadrics_cut_locallyOfFiniteType

variable {k : Type u} [Field k] {N : ℕ}

theorem towerRelativeDimension {X : Scheme.{u}} {j : X ⟶ AlgebraicGeometry.Proj (polyGrading k N)}
    {ls : List (Form k N)} (t : CutTower k N j ls) :
    ∀ (e : ℕ), ls.length + e = N → ∀ [IsClosedImmersion j],
      RelativeDimension (j ≫ projToSpecCoeff k N) e := by
  induction t with
  | nil =>
    intro e size _
    have eq : e = N := by simpa using size
    subst e
    let p := projToSpecCoeff k N
    letI : SmoothOfRelativeDimension N p :=
      Stacks.AlgebraicGeometry.ProjPolyChart.smoothOfRelativeDimension_projToSpecCoeff k N
    letI : Smooth p := SmoothOfRelativeDimension.smooth N p
    simp only [Category.id_comp]
    exact relativeDimension_of_open_square (𝟙 _) p p (𝟙 _) (by simp) fun x =>
      fiberDimensionAt_eq_of_smoothOfRelativeDimension p N x
  | @snoc X j xs prev f reg ih =>
    intro e size _
    letI := prev.closedImmersion
    let D := cutIdeal j f
    let p := j ≫ projToSpecCoeff k N
    have size' : xs.length + (e+1) = N := by simpa [Nat.add_assoc,Nat.add_comm 1 e] using size
    have eff := (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X _ (cutSection j f)).2 reg
    have h := relativeDimension_of_isRelativeEffectiveCartierDivisor p e (ih (e+1) size') D
      ⟨eff,flat_of_isField_stalk _ (fun x => isField_stalk_Spec_field k ((D.subschemeι ≫ p) x))⟩
    simpa only [Category.assoc,p] using h
  | @overIso X Y j b xs prev e tri ih =>
    intro d size _
    letI := prev.closedImmersion
    let p := projToSpecCoeff k N
    apply relativeDimension_of_open_square e.hom (j ≫ p) (b ≫ p) (𝟙 _) (by rw [← Category.assoc,tri,Category.comp_id])
    exact fun y => (relativeDimension_iff_forall_topologicalKrullDimAt _ d).mp (ih d size) (e.hom y)

/-- The actual comparison of constants on any positive-dimensional regular
complete intersection of positive-degree forms makes it connected. -/
theorem towerConnected {X : Scheme.{u}} {j : X ⟶ AlgebraicGeometry.Proj (polyGrading k N)}
    [IsClosedImmersion j] {ls : List (Form k N)} (t : CutTower k N j ls) (room : ls.length < N)
    (pos : ∀ f ∈ ls, 0 < f.1) : ConnectedSpace X := by
  let P := AlgebraicGeometry.Proj (polyGrading k N)
  let p := projToSpecCoeff k N
  let T : P.Modules := twistingSheaf (polyGrading k N) 0
  let s := j ≫ p
  have bij : Function.Bijective (recognitionRestriction p T j) := by
    change Function.Bijective (pullbackSectionTop j T)
    rw [← funext (pullbackGlobalSections_eq_pullbackSectionTop j T)]
    exact towerSections t room 0 fun f h => by exact_mod_cast pos f h
  have hO := (LinearEquiv.ofBijective (recognitionRestriction p T j) bij).finrank_eq.symm.trans
    ((finrank_globalSectionsOverField k p T).trans
      ((cohomologyOverFieldIsoRestrictScalarsCoeffScalar k N T 0).toLinearEquiv.finrank_eq.trans
        (twistCohomologyIsoHomogeneous k N 0 (by decide)).toLinearEquiv.finrank_eq))
  have one : Module.finrank k (globalSectionsOverField k s (cutTwist j 0)) = 1 := by
    refine hO.trans ?_
    rw [MvPolynomial.finrank_homogeneousSubmodule,Fintype.card_fin]
    simp
  have hunit := (finrank_cohomologyOverField_eq_of_iso k s (cutTwistUnit j) 0).symm.trans
    ((finrank_globalSectionsOverField k s (cutTwist j 0)).symm.trans one)
  letI : Algebra k Γ(X,⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ s.appTop).hom.toAlgebra
  letI := isIso_globalSections_of_finrank_eq_one s
    ((finrank_cohomologyOverField_zero_unit_eq_finrank_globalSections k s).symm.trans hunit)
  exact connectedSpace_of_isIso_globalSections k s

theorem modelGeometry {X : Scheme.{u}} (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 6))
    [IsClosedImmersion j] (a b c : polyGrading k 6 2) (reg : RegularTriple a b c)
    (ker : j.ker = tripleIdeal a b c) (smooth : Smooth (j ≫ projToSpecCoeff k 6)) :
    IsProjectiveVariety k (j ≫ projToSpecCoeff k 6) ∧ IsIntegral X ∧ topologicalKrullDim X = 3 := by
  let p := projToSpecCoeff k 6
  let s := j ≫ p
  letI : Smooth s := smooth
  have t := modelTower j a b c reg ker
  letI : ConnectedSpace X := towerConnected t (by change 3 < 6; decide) (by
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl <;> change 0 < 2 <;> decide)
  letI : IsIntegral X := Stacks.Chow.isIntegral_of_connectedSpace_of_smooth s
  letI : IsVariety k s := {}
  let iso := (polynomialComparison k 6).iso
  have base : iso.hom ≫ p = (projectiveSpaceOver 6 (Spec (.of k)) ↘ Spec (.of k)) :=
    (polynomialComparison k 6).toBase
  refine ⟨(isProjectiveVariety_iff k s).2 ⟨inferInstance,⟨6,j ≫ iso.inv,inferInstance,?_⟩⟩,inferInstance,
    topologicalKrullDim_eq_of_relativeDimension s (towerRelativeDimension t 3 (by change 3 + 3 = 6; decide))⟩
  rw [Category.assoc,← base,iso.inv_hom_id_assoc]

theorem modelHyperplaneRank {X : Scheme.{u}} (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 6))
    [IsClosedImmersion j] (a b c : polyGrading k 6 2) (reg : RegularTriple a b c)
    (ker : j.ker = tripleIdeal a b c) :
    Module.finrank k (globalSectionsOverField k (j ≫ projToSpecCoeff k 6) (cutTwist j 1)) = 7 := by
  let p := projToSpecCoeff k 6
  let T := twistingSheaf (polyGrading k 6) (1 : ℤ)
  have bij : Function.Bijective (recognitionRestriction p T j) := by
    change Function.Bijective (pullbackSectionTop j T)
    rw [← funext (pullbackGlobalSections_eq_pullbackSectionTop j T)]
    exact modelSections j a b c reg ker 1 (by decide)
  refine (LinearEquiv.ofBijective (recognitionRestriction p T j) bij).finrank_eq.symm.trans
    ((finrank_globalSectionsOverField k p T).trans
      ((cohomologyOverFieldIsoRestrictScalarsCoeffScalar k 6 T 0).toLinearEquiv.finrank_eq.trans ?_))
  change Module.finrank k (twistCohomology k 6 1 0) = 7
  rw [(twistCohomologyIsoHomogeneous k 6 1 (by decide)).toLinearEquiv.finrank_eq,
    MvPolynomial.finrank_homogeneousSubmodule,Fintype.card_fin]
  decide

end FanoThreefolds.PanelE.GenusFive

end

section

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.AlgebraicGeometry.RegularIdealSheaf
open FanoThreefolds.PanelG.RegularCut

universe u
namespace FanoThreefolds.PanelE.GenusFive
attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] cutBaseInvertible cutTwistInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
variable {k : Type u} [Field k] {N : ℕ}

theorem towerRegularImmersion {X : Scheme.{u}} {j : X ⟶ AlgebraicGeometry.Proj (polyGrading k N)}
    {ls : List (Form k N)} (t : CutTower k N j ls) :
    letI := t.closedImmersion
    IsRegularImmersion j := by
  induction t with
  | nil =>
    let P := AlgebraicGeometry.Proj (polyGrading k N)
    letI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian (projToSpecCoeff k N)
    exact isRegularImmersion_of_isQuasiRegularImmersion (𝟙 P)
      (isQuasiRegularImmersion_of_isOpenImmersion (𝟙 P))
  | @snoc X j xs prev f reg ih =>
    letI := prev.closedImmersion
    have cart := (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X _ (cutSection j f)).2 reg
    exact Stacks.AlgebraicGeometry.isRegularImmersion_comp (cutIdeal j f).subschemeι j
      (Stacks.AlgebraicGeometry.isRegularImmersion_subschemeι_of_isEffectiveCartierDivisor _ cart) ih
  | @overIso X Y j b xs prev e tr ih =>
    letI := prev.closedImmersion
    subst b
    exact Stacks.AlgebraicGeometry.isRegularImmersion_comp_iso e j ih

/-- A regular sequence on polynomial projective space gives both an lci stalk
and a Cohen--Macaulay stalk at every point of every prefix. -/
theorem towerStalks {X : Scheme.{u}} {j : X ⟶ AlgebraicGeometry.Proj (polyGrading k N)}
    [IsClosedImmersion j] {ls : List (Form k N)} (t : CutTower k N j ls) (x : X) :
    letI := LocallyOfFiniteType.isLocallyNoetherian (projToSpecCoeff k N)
    letI := isLocallyNoetherian_of_isClosedImmersion j
    LocalCompleteIntersection.IsCompleteIntersectionRing (X.presheaf.stalk x) ∧
      IsCohenMacaulayLocalRing (X.presheaf.stalk x) := by
  let P := AlgebraicGeometry.Proj (polyGrading k N)
  letI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian (projToSpecCoeff k N)
  letI : IsLocallyNoetherian X := isLocallyNoetherian_of_isClosedImmersion j
  let R := P.presheaf.stalk (j x)
  let B := X.presheaf.stalk x
  let φ : R →+* B := (j.stalkMap x).hom
  letI : IsRegularLocalRing R := Stacks.AlgebraicGeometry.ProjPolyChart.isRegularLocalRing_stalk_proj k N (j x)
  letI : IsRegularRing R := ((IsLocalRing.isRegularRing_tfae (R := R)).out 1 3).mp
    (inferInstance : IsRegularLocalRing R)
  obtain ⟨rs,gen,reg,mem⟩ := exists_regularSequence_ker_stalkMap j
    (isQuasiRegularIdealSheaf_definingIdealOfHom j (((regularImmersion_tfae j).out 1 4).mp
      (towerRegularImmersion t))) x
  let m := IsLocalRing.maximalIdeal R
  letI : m.IsPrime := (IsLocalRing.maximalIdeal.isMaximal R).isPrime
  letI : IsLocalization.AtPrime R m := IsLocalization.of_le_isUnit
    (fun a ha => IsLocalRing.notMem_maximalIdeal.mp ha)
  have sub : RingHom.ker φ ≤ m := IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top φ)
  have map : RingHom.ker φ = (RingHom.ker φ).map (algebraMap R R) := by simp
  have criterion : LocalCompleteIntersection.IsCompleteIntersectionCompleteLocalRing
       (AdicCompletion (IsLocalRing.maximalIdeal B) B) ↔
       ∃ ys : List R, RingTheory.Sequence.IsRegular R ys ∧
         Ideal.ofList ys = (RingHom.ker φ).map (algebraMap R R) :=
    (LocalCompleteIntersection.quotient_regular_ring_tfae m (RingHom.ker φ) sub R B φ
      (j.stalkMap_surjective x) map).out 1 2
  obtain ⟨loc,cm⟩ := exists_isLocalRing_and_isCohenMacaulayLocalRing_quotient_ofList
    (IsRegularLocalRing.isCohenMacaulayLocalRing R) rs mem reg
  letI := loc
  let e : (R ⧸ Ideal.ofList rs) ≃+* B := (Ideal.quotEquivOfEq gen).trans
    (RingHom.quotientKerEquivOfSurjective (f := φ) (j.stalkMap_surjective x))
  exact ⟨(criterion.2 ⟨rs,reg,gen.trans map⟩).2, (isCohenMacaulayLocalRing_iff_of_ringEquiv e).1 cm⟩

theorem towerSerre {X : Scheme.{u}} {j : X ⟶ AlgebraicGeometry.Proj (polyGrading k N)}
    [IsClosedImmersion j] {ls : List (Form k N)} (t : CutTower k N j ls) (n : ℕ) :
    letI := LocallyOfFiniteType.isLocallyNoetherian (projToSpecCoeff k N)
    letI := isLocallyNoetherian_of_isClosedImmersion j
    HasPropertySk X n := by
  letI := LocallyOfFiniteType.isLocallyNoetherian (projToSpecCoeff k N)
  letI := isLocallyNoetherian_of_isClosedImmersion j
  have cm : IsCohenMacaulay X := by
    apply ((isCohenMacaulay_tfae_stalk X).out 1 2 rfl rfl).mpr
    refine ⟨inferInstance,fun x => ?_⟩
    exact ⟨inferInstanceAs (IsNoetherianRing (X.presheaf.stalk x)),(towerStalks t x).2⟩
  exact (isCohenMacaulay_iff_forall_hasPropertySk X).1 cm n

end FanoThreefolds.PanelE.GenusFive

end

section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.AlgebraicGeometry.ProjBaseChange (polynomialComparison)
open FanoThreefolds.PanelG.RegularCut

universe u
namespace FanoThreefolds.PanelE.GenusFive
attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] cutBaseInvertible cutTwistInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
attribute [local instance] quadrics_cut_locallyOfFiniteType
variable {k : Type u} [Field k] [PerfectField k]

/-- Every codimension-at-most-one point of a closed equidimensional
fourfold or fivefold in P⁶ specializes to the fixed embedded threefold.
Regularity along that threefold therefore suffices for R₁. -/
theorem regularInCodimension_of_embedded_threefold {X Y : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 6)) [IsClosedImmersion j]
    (h : Y ⟶ X) [IsClosedImmersion h] [Nonempty Y] (hd : topologicalKrullDim Y = 3)
    (d : ℕ) (big : 4 ≤ d) (rel : RelativeDimension (j ≫ projToSpecCoeff k 6) d)
    (regularOn : ∀ y : Y, IsRegularLocalRing (X.presheaf.stalk (h y))) :
    letI := LocallyOfFiniteType.isLocallyNoetherian (projToSpecCoeff k 6)
    letI := isLocallyNoetherian_of_isClosedImmersion j
    IsRegularInCodimension X 1 := by
  let p := projToSpecCoeff k 6
  let q := j ≫ p
  let j' := j ≫ (polynomialComparison k 6).iso.inv
  let i' := h ≫ j'
  letI : IsLocallyNoetherian X := by
    letI := LocallyOfFiniteType.isLocallyNoetherian (projToSpecCoeff k 6)
    exact isLocallyNoetherian_of_isClosedImmersion j
  have op : IsOpen {x : X | IsRegularLocalRing (X.presheaf.stalk x)} := by
    rw [← smoothAt_locus_eq_regular_locus k q]
    exact isOpen_smoothAt_locus q
  intro x low
  let Z : Set X := closure {x}
  have xZ : x ∈ Z := subset_closure (Set.mem_singleton _)
  letI : Nonempty X := ⟨x⟩
  letI : Nonempty Z := ⟨⟨x,xZ⟩⟩
  have hdim : topologicalKrullDim X = (d : WithBot ℕ∞) := topologicalKrullDim_eq_of_relativeDimension q rel
  have bound : topologicalKrullDim Z ≤ (d : WithBot ℕ∞) := (topologicalKrullDim_subspace_le X Z).trans hdim.le
  have nb : topologicalKrullDim Z ≠ ⊥ := fun hz =>
    ((topologicalKrullDim_eq_bot_iff_isEmpty Z).mp hz).false ⟨x,xZ⟩
  obtain ⟨a,ha⟩ := WithBot.ne_bot_iff_exists.mp nb
  have finite : a ≠ ⊤ := by
    rintro rfl
    rw [←ha] at bound
    exact ENat.natCast_ne_top d (top_le_iff.mp (WithBot.coe_le_coe.mp bound))
  obtain ⟨r,rfl⟩ := ENat.ne_top_iff_exists.mp finite
  have zdim : topologicalKrullDim Z = (r : WithBot ℕ∞) := ha.symm
  have formula := topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk k X q x
  rw [← topologicalKrullDim_closure_singleton_eq_trdeg k X q x] at formula
  have atx := (topologicalKrullDimAt_eq_fiber_of_subsingleton q x).trans
    ((relativeDimension_iff_forall_topologicalKrullDimAt q d).1 rel x)
  change topologicalKrullDimAt X x = topologicalKrullDim Z + _ at formula
  have ineq : (d : WithBot ℕ∞) ≤ (r : WithBot ℕ∞) + 1 := by
    rw [← atx,formula,zdim]
    exact add_le_add le_rfl low
  have numer : d ≤ r + 1 := by exact_mod_cast ineq
  obtain ⟨point,⟨u,hu,eq⟩,v,ev⟩ := inter_nonempty_projectiveSpaceOverRing k 6 r 3
    (j' '' Z) (Set.range i'.base) (j'.isClosedEmbedding.isClosedMap _ isClosed_closure)
    i'.isClosedEmbedding.isClosed_range ⟨j' x,x,xZ,rfl⟩ (Set.range_nonempty _)
    (((j'.isEmbedding.homeomorphImage _).isHomeomorph.topologicalKrullDim_eq _).symm.trans zdim)
    ((topologicalKrullDim_range_eq i').trans hd) (by omega)
  have uv : u = h v := j'.isEmbedding.injective (eq.trans ev.symm)
  have spec : x ⤳ h v := specializes_iff_mem_closure.2 (uv ▸ hu)
  exact spec.mem_open op (regularOn v)

theorem regularAlongCartier {Y : Scheme.{u}} [IsLocallyNoetherian Y]
    (D : Y.IdealSheafData) (cart : Stacks.Divisors.IsEffectiveCartierDivisor D) (z : D.subscheme)
    (reg : IsRegularLocalRing (D.subscheme.presheaf.stalk z)) :
    IsRegularLocalRing (Y.presheaf.stalk (D.subschemeι z)) := by
  have hz : D.subschemeι z ∈ D.support := by
    change D.subschemeι z ∈ (D.support : Set Y)
    rw [← D.range_subschemeι]
    exact ⟨z,rfl⟩
  apply isRegularLocalRing_stalk_of_isEffectiveCartierDivisor_of_stalk D cart _ hz
  have eq : IdealSheafData.subschemePoint D (D.subschemeι z) hz = z := by
    apply D.subschemeι.isEmbedding.injective
    rfl
  rw [eq]
  exact reg

end FanoThreefolds.PanelE.GenusFive

end

section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.Picard
open Stacks.PuncturedSpectrumPicard
open FanoThreefolds.PanelG.RegularCut

universe u
namespace FanoThreefolds.PanelE.GenusFive
attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] cutBaseInvertible cutTwistInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
attribute [local instance] quadrics_cut_locallyOfFiniteType
variable {k : Type u} [Field k] {N : ℕ}

theorem prefixTwistAmple {X : Scheme.{u}} (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k N))
    [IsClosedImmersion j] (n : ℕ) (hn : 0 < n) : Scheme.Modules.IsAmple X (cutTwist j n) := by
  let P := AlgebraicGeometry.Proj (polyGrading k N)
  let T : ℤ → P.Modules := twistingSheaf (polyGrading k N)
  let cov := Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k N
  letI (a : ℤ) : Stacks.Ample.IsInvertibleModule P (T a) := cutBaseInvertible k N a
  obtain ⟨e⟩ := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.nonempty_tensorPowModule_iso_twistingSheaf
    (polyGrading k N) cov n
  let L := Stacks.Ample.tensorPowModule P (T 1) n
  letI : Stacks.Ample.IsInvertibleModule P L := Stacks.Ample.isInvertibleModule_tensorPowModule P (T 1) n
  have a := Stacks.AmplePositivePower.isAmple_tensorPowModule_of_isAmple (X := P) (T 1) n hn
    (Stacks.ProjectiveSpace.isAmple_twistingSheaf_one k N)
  exact Scheme.Modules.isAmple_modulePullback_of_isClosedImmersion j (T n)
    (Scheme.Modules.isAmple_of_iso e ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple P L).2 a))

theorem prefixVanishing {X : Scheme.{u}} {j : X ⟶ AlgebraicGeometry.Proj (polyGrading k N)}
    {ls : List (Form k N)} (t : CutTower k N j ls) (room : ls.length+3 < N)
    (sur : Function.Surjective (schemePullbackClass j)) : PicardIntermediateVanishing X := by
  let P := AlgebraicGeometry.Proj (polyGrading k N)
  intro L hL q q₁ q₃
  obtain ⟨c,hc⟩ := sur (X.picardClass L hL)
  obtain ⟨M,hM,rfl⟩ := Stacks.SheafOfModules.exists_picardClass_eq P.presheaf P.ringCatIsSheaf c
  obtain ⟨n,⟨e⟩⟩ := Stacks.PicardUFD.exists_iso_twistingSheaf_general k N M hM
  let hpb := Stacks.RingedSpace.modulePullback_isInvertible_of j.toLRSHom.toShHom M hM
  have eq := (pullbackClass_classOf j.toLRSHom.toShHom M hM).symm.trans hc
  obtain ⟨f⟩ := (Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ hpb hL).1 eq
  let iso : L ≅ cutTwist j n := f.symm ≪≫ (Scheme.Modules.pullback j).mapIso e
  exact (towerVanish t n q (by omega) (by omega)).of_iso ((cutCohom X q).mapIso iso)

/-- Extend a line bundle across an actual next Cartier cut. The affine
nonvanishing locus leaves only finitely many closed punctures in any
neighbourhood of the cut. Their complete-intersection local rings have
dimension at least four and hence trivial punctured local Picard group. -/
theorem prefixPicardStep {X : Scheme.{u}} [IsIntegral X]
    {j : X ⟶ AlgebraicGeometry.Proj (polyGrading k N)} [IsClosedImmersion j]
    {ls : List (Form k N)} (t : CutTower k N j ls) (d : ℕ) (size : ls.length+d=N)
    (big : 4 ≤ d) (sur : Function.Surjective (schemePullbackClass j))
    (f : Form k N) (pos : 0 < f.1)
    (reg : IsRegularSection X.sheaf.obj X.ringCatSheaf.property (cutSection j f)) :
    Function.Surjective (schemePullbackClass (cutIdeal j f).subschemeι) := by
  let p := projToSpecCoeff k N
  let q := j ≫ p
  let D := cutIdeal j f
  let L := cutTwist j (f.1 : ℤ)
  let z := cutSection j f
  letI : LocallyOfFiniteType q := inferInstanceAs (LocallyOfFiniteType (j ≫ projToSpecCoeff k N))
  letI : IsProper q := inferInstanceAs (IsProper (j ≫ projToSpecCoeff k N))
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian q
  letI : CompactSpace X := (quasiCompact_iff_compactSpace q).1 inferInstance
  letI : IsNoetherian X := ⟨⟩
  letI : IsVariety k q := ⟨⟩
  letI : IsProperVariety k q := ⟨⟩
  letI hD : Stacks.Divisors.IsEffectiveCartierDivisor D :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X L z).2 reg
  have rel := towerRelativeDimension t d size
  have dim := topologicalKrullDim_eq_of_relativeDimension q rel
  have ample := prefixTwistAmple j f.1 pos
  have aD : Scheme.Modules.IsAmple X (Stacks.Divisors.divisorSheaf D) :=
    Scheme.Modules.isAmple_of_iso (invertibleSheafIsoZeroSchemeOfIsRegularSection L z reg) ample
  have ext (U : X.Opens) (contain : (D.support : Set X) ⊆ U) :
      Function.Surjective (schemePullbackClass U.ι) := by
    let v := z.eval (op ⊤)
    let V := Stacks.NonvanishingOpen.nonvanishingOpen X L v
    let Z : Closeds X := ⟨(U : Set X)ᶜ,U.isOpen.isClosed_compl⟩
    have aff : IsAffineOpen V :=
      Stacks.AmpleNonvanishingUniversallyClosed.isAffineOpen_nonvanishingOpen_of_isAmple L
        ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple _ L).1 ample)
        (Stacks.SectionRingProjMorphism.ToSpecZero.universallyClosed_toSpecΓ q) v
    have inside : (Z : Set X) ⊆ V := by
      intro x hx
      apply (mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme L v x).2
      exact fun mem => hx (contain (Scheme.IdealSheafData.mem_supportSet_iff_mem_support.mp mem))
    obtain ⟨fin,closed⟩ := quadrics_finite_closed_of_affine q Z V aff inside
    apply quadrics_picard_fill_punctures U fin
    intro x hx
    have hc := closed x hx
    have localDim : ringKrullDim (X.presheaf.stalk x) = (d : WithBot ℕ∞) :=
      (topologicalKrullDimAt_eq_ringKrullDim_stalk_of_closed_point q x hc).symm.trans
        ((topologicalKrullDimAt_eq_fiber_of_subsingleton q x).trans
          ((relativeDimension_iff_forall_topologicalKrullDimAt q d).mp rel x))
    refine ⟨hc,subsingleton_picardGroup_puncturedSpectrum_of_completeIntersection _
      (towerStalks t x).1 ?_⟩
    rw [localDim]
    exact_mod_cast big
  have lift : Function.Surjective (schemePullbackClass (D ^ (0+1)).subschemeι) := by
    intro c
    obtain ⟨M,free,base⟩ := quadrics_picard_lift_tower (prefixVanishing t (by omega) sur) D hD c
    exact quadrics_picard_extend_algebraization q D aD (towerSerre t 3)
      (by rw [dim]; exact_mod_cast (show 3 ≤ d by omega)) ext c M free base
  exact (congrArg (fun I : X.IdealSheafData => Function.Surjective (schemePullbackClass I.subschemeι))
    (pow_one D)).mp lift

end FanoThreefolds.PanelE.GenusFive

end

section

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.Picard (schemePullbackClass schemePullbackClass_comp schemePullbackClass_id)
open FanoThreefolds.PanelG.RegularCut

universe u
namespace FanoThreefolds.PanelE.GenusFive
attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] cutBaseInvertible cutTwistInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
attribute [local instance] quadrics_cut_locallyOfFiniteType

variable {k : Type u} [Field k] [PerfectField k]

/-- Picard restriction down each genuine Cartier prefix. A fixed embedded
threefold in the regular locus is carried through the induction. -/
theorem towerPicard {X : Scheme.{u}} {j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 6)}
    {ls : List (Form k 6)} (t : CutTower k 6 j ls) :
    ∀ (small : ls.length ≤ 3) (pos : ∀ f ∈ ls, 0 < f.1) {T : Scheme.{u}}
      [Nonempty T] (h : T ⟶ X) [IsClosedImmersion h], topologicalKrullDim T = 3 →
      (∀ z : T, IsRegularLocalRing (X.presheaf.stalk (h z))) →
      Function.Surjective (schemePullbackClass j) := by
  induction t with
  | nil =>
    intro _ _ _ _ _ _ _ _ z
    exact ⟨z,schemePullbackClass_id _ _⟩
  | @overIso X Y j b xs prev e triangle ih =>
    intro small pos T _ h _ dim reg
    have base := ih small pos (h ≫ e.hom) dim (fun z => by
      letI : IsRegularLocalRing (Y.presheaf.stalk (h z)) := reg z
      letI : IsIso (e.hom.stalkMap (h z)) := ((isIso_iff_isIso_stalkMap e.hom).1 e.isIso_hom).2 (h z)
      change IsRegularLocalRing (X.presheaf.stalk (e.hom (h z)))
      exact IsRegularLocalRing.of_ringEquiv (asIso (e.hom.stalkMap (h z))).commRingCatIsoToRingEquiv.symm)
    intro c
    obtain ⟨a,ha⟩ := base (schemePullbackClass e.inv c)
    refine ⟨a,?_⟩
    rw [← triangle,← schemePullbackClass_comp,ha,schemePullbackClass_comp,e.hom_inv_id,schemePullbackClass_id]
  | @snoc X j xs prev f reg ih =>
    intro small pos T _ h _ dim regOn
    letI := prev.closedImmersion
    let p := projToSpecCoeff k 6
    let q := j ≫ p
    let D := cutIdeal j f
    let incl := D.subschemeι
    letI : IsLocallyNoetherian X := by
      letI := LocallyOfFiniteType.isLocallyNoetherian p
      exact isLocallyNoetherian_of_isClosedImmersion j
    have cart : Stacks.Divisors.IsEffectiveCartierDivisor D :=
      (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X _ (cutSection j f)).2 reg
    have regX (z : T) : IsRegularLocalRing (X.presheaf.stalk ((h ≫ incl) z)) :=
      regularAlongCartier D cart (h z) (regOn z)
    simp only [List.length_append,List.length_cons,List.length_nil] at small
    have pp (a) (ha : a ∈ xs) : 0 < a.1 := pos a (by simp [ha])
    have pf : 0 < f.1 := pos f (by simp)
    have sur := ih (by omega) pp (h ≫ incl) dim regX
    let d := 6 - xs.length
    have size : xs.length + d = 6 := by dsimp [d]; omega
    have big : 4 ≤ d := by dsimp [d]; omega
    have r1 := regularInCodimension_of_embedded_threefold j (h ≫ incl) dim d big
      (towerRelativeDimension prev d size) regX
    letI : IsNormal X := (isNormal_iff_hasPropertySk_two_and_isRegularInCodimension_one X).2
      ⟨towerSerre prev 2,r1⟩
    letI : ConnectedSpace X := towerConnected prev (by omega) pp
    letI : IsIntegral X := Stacks.Chow.isIntegral_of_connectedSpace_of_isNormal
    have step := prefixPicardStep prev d size big sur f pf reg
    intro c
    obtain ⟨b,hb⟩ := step c
    obtain ⟨a,ha⟩ := sur b
    exact ⟨a, by rw [← schemePullbackClass_comp,ha,hb]⟩

theorem modelPicardRestriction {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 6)) [IsClosedImmersion j]
    (a b c : polyGrading k 6 2) (reg : RegularTriple a b c)
    (ker : j.ker = tripleIdeal a b c) (sm : Smooth (j ≫ projToSpecCoeff k 6)) :
    Function.Surjective (Stacks.SheafOfModules.pullbackPicardHom j) := by
  let s := j ≫ projToSpecCoeff k 6
  letI : Smooth s := sm
  obtain ⟨_,integ,hd⟩ := modelGeometry j a b c reg ker sm
  letI := integ
  have sur := towerPicard (modelTower j a b c reg ker) (by change 3 ≤ 3; decide) (by
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl <;> change 0 < 2 <;> decide) (𝟙 X)
    hd (fun x => isRegularLocalRing_stalk_of_smooth_over_field s x)
  intro z
  obtain ⟨v,hv⟩ := sur z
  exact ⟨v,(schemePullbackClass_eq_pullbackPicardHom j v).symm.trans hv⟩

end FanoThreefolds.PanelE.GenusFive

end

section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.SheafOfModules (pullbackPicardHom)
open FanoThreefolds.PanelG.RegularCut

universe u
namespace FanoThreefolds.PanelE.GenusFive
attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] cutBaseInvertible cutTwistInvertible
@[instance_reducible] noncomputable local instance constructionTensor (X : Scheme.{u}) : MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- Surjective ambient Picard restriction generates the actual Picard group;
the nonzero cube makes multiplication by the hyperplane class injective. -/
theorem hyperplanePicard_of_nonzero_cube {k : Type u} [Field k] {N : ℕ} {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k N)) (sur : Function.Surjective (pullbackPicardHom j))
    (s : X ⟶ Spec (.of k)) [IsProper s] (dim : topologicalKrullDim X ≤ 3)
    (hH : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf (cutTwist j 1))
    (nz : selfIntersectionNumber k s (𝟙 X) 3 dim (cutTwist j 1) ≠ 0) :
    Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass (cutTwist j 1) hH)) := by
  classical
  let c := X.picardClass (cutTwist j 1) hH
  let f := (pullbackPicardHom j).comp (Stacks.PicardUFD.twistPicardHom k N)
  have one : f 1 = c := Stacks.SheafOfModules.pullbackPicardHom_picardClass j _
    (Stacks.PicardUFD.isInvertible_twistingSheaf k N 1)
  let B := picardIntersection k s (𝟙 X) 3 dim
  let v := B.toLinearMap (fun _ => c) 0
  have val : B (fun _ => c) ≠ 0 := fun h => nz
    ((picardIntersection_picardClass k s (𝟙 X) 3 dim (fun _ => cutTwist j 1)).symm.trans h)
  have vc : v c ≠ 0 := by simpa [v,MultilinearMap.toLinearMap_apply,Function.update_eq_self] using val
  constructor
  · intro a b hab
    change a • c = b • c at hab
    apply mul_right_cancel₀ vc
    simpa [map_zsmul,zsmul_eq_mul] using congrArg v hab
  · intro z
    obtain ⟨a,ha⟩ := sur z
    obtain ⟨n,rfl⟩ := Stacks.PicardUFD.twistPicardHom_surjective_general k N a
    refine ⟨n,?_⟩
    change n • c = z
    rw [← one]
    exact (DFunLike.congr_fun ((zmultiplesHom X.picardGroup).apply_symm_apply f) n).trans ha

set_option maxHeartbeats 1100000 in
theorem modelStatement_proved : ModelStatement.{u} := by
  classical
  intro k _ _ _ X j _ a b c reg ker hs
  let p := projToSpecCoeff k 6
  let s := j ≫ p
  let H := cutTwist j 1
  let W := canonicalBundle s
  let A := sheafDual W
  obtain ⟨proj,integ,hd⟩ := modelGeometry j a b c reg ker hs
  letI : Smooth s := hs
  letI : IsProjectiveVariety k s := proj
  letI : MMP.Mori.IsVariety k s := proj.toIsVariety
  letI : IsProper s := isProper_of_isProjectiveMorphism s proj.isProjective
  letI : IsIntegral X := integ
  letI : SmoothOfRelativeDimension 3 s := MMP.Intersection.smoothOfRelativeDimension_of_isVariety s 3 hd
  letI hH : Stacks.Ample.IsInvertibleModule X H := cutTwistInvertible j 1
  letI hW : Stacks.Ample.IsInvertibleModule X W := Stacks.Discriminant.isInvertible_relativeDifferentialForms s 3
  letI hA : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s hd
  obtain ⟨⟨w⟩,_,cube⟩ := modelCanonicalCube j a b c reg ker
  let prod : W ⊗ H ≅ 𝟙_ X.Modules :=
    whiskerRightIso w H ≪≫ cutTwistProduct j (-1) 1 0 (by decide) ≪≫ cutTwistUnit j
  let anti : A ≅ H :=
    (Stacks.SheafOfModules.Invertible.tensorInverseIsoDualSheaf X.presheaf X.ringCatSheaf.2 W H prod).symm
  have amp : Scheme.Modules.IsAmple X H := prefixTwistAmple j 1 (by decide)
  have vol : selfIntersectionNumber k s (𝟙 X) 3 hd.le A = 8 :=
    (intersectionNumber_eq_of_forall_iso k s (𝟙 X) 3 hd.le (fun _ => A) (fun _ => H) (fun _ => ⟨anti⟩)).trans cube
  let h := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ H).2 hH
  let w' := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 hA
  have same : X.picardClass A w' = X.picardClass H h := (X.picardClass_eq_iff A H w' h).2 ⟨anti⟩
  have gen := hyperplanePicard_of_nonzero_cube j (modelPicardRestriction j a b c reg ker hs) s hd.le h
    (by rw [cube]; decide)
  obtain ⟨C⟩ := exists_properCurve_of_dim_three s hd
  refine ⟨proj,hs,integ,hd,inferInstanceAs (IsProper s),hH,hW,hA,⟨w⟩,⟨anti⟩,amp,
    Scheme.Modules.isAmple_of_iso anti.symm amp,cube,vol,?_,modelHyperplaneRank j a b c reg ker,
    modelSections j a b c reg ker 1 (by decide),h,gen,picardNumber_one_of_ample_picardGenerator s H C amp gen.2,?_⟩
  · intro g
    rw [vol]
    omega
  · refine ⟨⟨by decide,X.picardClass H h,same.trans (one_zsmul _).symm⟩,?_⟩
    rintro n ⟨_,L,root⟩
    obtain ⟨m,hm⟩ := gen.2 L
    change m • X.picardClass H h = L at hm
    apply Int.le_of_dvd (by decide : 0 < (1 : ℤ))
    refine ⟨m,gen.1 ?_⟩
    change (1 : ℤ) • X.picardClass H h = (n*m) • X.picardClass H h
    rw [one_zsmul,mul_zsmul,hm,←root,same]

end FanoThreefolds.PanelE.GenusFive

end

