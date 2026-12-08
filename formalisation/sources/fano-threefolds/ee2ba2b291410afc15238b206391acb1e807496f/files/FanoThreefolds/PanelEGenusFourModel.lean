import FanoThreefolds.PanelEGenusFourTarget
import FanoThreefolds.PanelGRegularCutEquations
import FanoThreefolds.QuadricsEmbedded
import FanoThreefolds.QuadricsSuppliedGeometry
import FanoThreefolds.PanelGRegularCutProof
import FanoThreefolds.QuadricsSuppliedNumerics
import FanoThreefolds.QuadricsSuppliedPicard

section

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelG.RegularCut

universe u
namespace FanoThreefolds.PanelE.GenusFour
attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] cutBaseInvertible cutTwistInvertible
variable {k : Type u} [Field k]

noncomputable abbrev secondIdeal (F : polyGrading k 5 2) (G : polyGrading k 5 3) :=
  (equationIdeal G).comap (quadricIdeal k F).subschemeι

theorem quadric_ne_zero {F : polyGrading k 5 2} {G : polyGrading k 5 3} (reg : RegularPair F G) :
    F.val ≠ 0 := by
  let R := MvPolynomial (Fin 6) k
  have mono := ((RingTheory.Sequence.isRegular_cons_iff R F.val [G.val]).mp reg).1
  intro hf
  exact one_ne_zero (mono (show F.val • (1 : R) = F.val • (0 : R) by rw [hf]; simp))

theorem cubicCut_regular (F : polyGrading k 5 2) (G : polyGrading k 5 3) (reg : RegularPair F G) :
    let Q := quadricIdeal k F
    IsRegularSection Q.subscheme.sheaf.obj Q.subscheme.ringCatSheaf.property
      (cutSection Q.subschemeι (⟨3,G⟩ : Form k 5)) := by
  let a : Form k 5 := ⟨2,F⟩
  let b : Form k 5 := ⟨3,G⟩
  have h : formsIdeal [a] = quadricIdeal k F := by
    change formsIdeal [a] = equationIdeal a.2
    simpa only [List.nil_append,formsIdeal_nil,bot_sup_eq] using formsIdeal_snoc [] a
  exact (congrArg (fun I : (AlgebraicGeometry.Proj (polyGrading k 5)).IdealSheafData =>
    IsRegularSection I.subscheme.sheaf.obj I.subscheme.ringCatSheaf.property
      (cutSection I.subschemeι b)) h).mp (regular_cutSection_of_regular_append [a] b reg)

theorem cubicCut_cartier (F : polyGrading k 5 2) (G : polyGrading k 5 3) (reg : RegularPair F G) :
    Stacks.Divisors.IsEffectiveCartierDivisor (secondIdeal F G) := by
  let Q := quadricIdeal k F
  let b : Form k 5 := ⟨3,G⟩
  have r := (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection Q.subscheme _
    (cutSection Q.subschemeι b)).2 (cubicCut_regular F G reg)
  exact (congrArg Stacks.Divisors.IsEffectiveCartierDivisor (cutIdeal_eq_comap Q.subschemeι b)).mp r

theorem iteratedPresentation {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 5)) [IsClosedImmersion j]
    (F : polyGrading k 5 2) (G : polyGrading k 5 3) (ker : j.ker = pairIdeal F G) :
    ∃ e : X ≅ (secondIdeal F G).subscheme,
      e.hom ≫ (secondIdeal F G).subschemeι ≫ (quadricIdeal k F).subschemeι = j := by
  let Q := quadricIdeal k F
  let D := secondIdeal F G
  let i := D.subschemeι ≫ Q.subschemeι
  have ki : i.ker = pairIdeal F G := by
    change (((equationIdeal G).comap Q.subschemeι).subschemeι ≫ Q.subschemeι).ker = Q ⊔ equationIdeal G
    rw [Scheme.Hom.ker_comp,Scheme.IdealSheafData.ker_subschemeι,
      Stacks.IdealSheaf.map_comap_of_isClosedImmersion,Scheme.IdealSheafData.ker_subschemeι,sup_comm]
  have eq := ki.trans ker.symm
  let lift := IsClosedImmersion.lift i j eq.le
  letI : IsIso lift := IsClosedImmersion.isIso_lift i j eq
  exact ⟨asIso lift,IsClosedImmersion.lift_fac _ _ _⟩

end FanoThreefolds.PanelE.GenusFour

end

section

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.ProjectiveSpace.Cohomology
open FanoThreefolds.PanelG.RegularCut

universe u
namespace FanoThreefolds.PanelE.GenusFour
attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] cutBaseInvertible cutTwistInvertible
@[instance_reducible] noncomputable local instance modelMonoidal (X : Scheme.{u}) : MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

private theorem sectionsAcrossIso {X Y : Scheme.{u}} (j : X ⟶ Y) {L M : Y.Modules} (e : L ≅ M)
    (old : Function.Bijective (pullbackGlobalSections j L)) : Function.Bijective (pullbackGlobalSections j M) := by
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

private theorem composeSections {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (L : Z.Modules) (hg : Function.Bijective (pullbackGlobalSections g L))
    (hf : Function.Bijective (pullbackGlobalSections f ((Scheme.Modules.pullback g).obj L))) :
    Function.Bijective (pullbackGlobalSections (f ≫ g) L) := by
  let e := (Scheme.Modules.pullbackComp f g).app L
  rw [← pullbackGlobalSections_comp_hom f g L]
  exact (show Function.Bijective (e.hom.app ⊤) from
    ⟨Function.LeftInverse.injective (Scheme.Modules.app_inv_app e ⊤),
      Function.RightInverse.surjective (Scheme.Modules.app_inv_app e.symm ⊤)⟩).comp (hf.comp hg)

variable {k : Type u} [Field k] {X : Scheme.{u}}

theorem modelSections (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 5)) [IsClosedImmersion j]
    (F : polyGrading k 5 2) (G : polyGrading k 5 3) (reg : RegularPair F G)
    (ker : j.ker = pairIdeal F G) (n : ℤ) (hn : n ≤ 1) :
    Function.Bijective (pullbackSectionTop j (twistingSheaf (polyGrading k 5) n)) := by
  let Q := quadricIdeal k F
  let D := secondIdeal F G
  let t := cutSection Q.subschemeι (⟨3,G⟩ : Form k 5)
  let C := cutIdeal Q.subschemeι (⟨3,G⟩ : Form k 5)
  let V := cutTwist Q.subschemeι
  let p := projToSpecCoeff k 5
  have hf := quadric_ne_zero reg
  have cut := quadrics_regularCut_restriction (Q.subschemeι ≫ p) (V 3) t (cubicCut_regular F G reg)
    (V (n-3)) (quadrics_first_twist_vanishes F hf _ 0 (by omega))
    (quadrics_first_twist_vanishes F hf _ 1 (by omega))
  have snd : Function.Bijective (pullbackGlobalSections D.subschemeι (V n)) :=
    (congrArg (fun I : Q.subscheme.IdealSheafData => Function.Bijective (pullbackGlobalSections I.subschemeι (V n)))
      (cutIdeal_eq_comap Q.subschemeι (⟨3,G⟩ : Form k 5))).mp
        (sectionsAcrossIso C.subschemeι (quadricsTwistProduct Q.subschemeι (n-3) 3 n (by omega)) cut)
  let i := D.subschemeι ≫ Q.subschemeι
  let T := twistingSheaf (polyGrading k 5) n
  have both := composeSections D.subschemeι Q.subschemeι T (quadrics_first_sections F hf n hn) snd
  obtain ⟨e,tr⟩ := iteratedPresentation j F G ker
  have he := Stacks.Algebraization.bijective_pullbackGlobalSections_of_isIso_unit e.hom
    ((Scheme.Modules.pullback i).obj T)
  have all : Function.Bijective (pullbackGlobalSections j T) := tr ▸ composeSections e.hom i T both he
  exact (funext (pullbackGlobalSections_eq_pullbackSectionTop j T)) ▸ all

theorem modelSectionRanks (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 5)) [IsClosedImmersion j]
    (F : polyGrading k 5 2) (G : polyGrading k 5 3) (reg : RegularPair F G) (ker : j.ker = pairIdeal F G) :
    let s := j ≫ projToSpecCoeff k 5
    Module.finrank k (globalSectionsOverField k s (cutTwist j 0)) = 1 ∧
      Module.finrank k (globalSectionsOverField k s (cutTwist j 1)) = 6 := by
  intro s
  let p := projToSpecCoeff k 5
  let T : ℤ → (AlgebraicGeometry.Proj (polyGrading k 5)).Modules := twistingSheaf (polyGrading k 5)
  have rank (n : ℤ) (lo : 0 ≤ n) (hi : n ≤ 1) :
      Module.finrank k (globalSectionsOverField k s (cutTwist j n)) = (6+n.toNat-1).choose n.toNat := by
    have bij : Function.Bijective (recognitionRestriction p (T n) j) := modelSections j F G reg ker n hi
    refine (LinearEquiv.ofBijective (recognitionRestriction p (T n) j) bij).finrank_eq.symm.trans
      ((finrank_globalSectionsOverField k p (T n)).trans
        ((cohomologyOverFieldIsoRestrictScalarsCoeffScalar k 5 (T n) 0).toLinearEquiv.finrank_eq.trans ?_))
    change Module.finrank k (twistCohomology k 5 n 0) = _
    rw [(twistCohomologyIsoHomogeneous k 5 n lo).toLinearEquiv.finrank_eq,
      MvPolynomial.finrank_homogeneousSubmodule,Fintype.card_fin]
  exact ⟨(rank 0 (by decide) (by decide)).trans (by decide),
    (rank 1 (by decide) (by decide)).trans (by decide)⟩

end FanoThreefolds.PanelE.GenusFour

end

section

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.AlgebraicGeometry.ProjBaseChange (polynomialComparison)
open ProjectiveSpectrum.Proj (twistingSheaf)
open FanoThreefolds.PanelG.RegularCut
universe u
namespace FanoThreefolds.PanelE.GenusFour
attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] cutBaseInvertible cutTwistInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

theorem modelGeometry {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 5)) [IsClosedImmersion j]
    (F : polyGrading k 5 2) (G : polyGrading k 5 3) (reg : RegularPair F G)
    (ker : j.ker = pairIdeal F G) (smooth : Smooth (j ≫ projToSpecCoeff k 5)) :
    IsProjectiveVariety k (j ≫ projToSpecCoeff k 5) ∧ IsIntegral X ∧ topologicalKrullDim X = 3 := by
  let p := projToSpecCoeff k 5
  let s := j ≫ p
  letI : Smooth s := smooth
  letI : IsProper p := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 5
  letI : IsProper s := inferInstanceAs (IsProper (j ≫ p))
  have hunit := (finrank_cohomologyOverField_eq_of_iso k s (quadricsTwistZero j) 0).symm.trans
    ((finrank_globalSectionsOverField k s (cutTwist j 0)).symm.trans (modelSectionRanks j F G reg ker).1)
  letI : Algebra k Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ s.appTop).hom.toAlgebra
  letI := isIso_globalSections_of_finrank_eq_one s
    ((finrank_cohomologyOverField_zero_unit_eq_finrank_globalSections k s).symm.trans hunit)
  letI : ConnectedSpace X := connectedSpace_of_isIso_globalSections k s
  letI : IsIntegral X := Stacks.Chow.isIntegral_of_connectedSpace_of_smooth s
  letI : IsVariety k s := {}
  let b := (polynomialComparison k 5).iso
  have hb : b.hom ≫ p = (projectiveSpaceOver 5 (Spec (.of k)) ↘ Spec (.of k)) :=
    (polynomialComparison k 5).toBase
  refine ⟨(isProjectiveVariety_iff k s).2 ⟨inferInstance,⟨5,j ≫ b.inv,inferInstance,?_⟩⟩,inferInstance,?_⟩
  · rw [Category.assoc,← hb,b.inv_hom_id_assoc]
  · let Q := quadricIdeal k F
    let D := secondIdeal F G
    letI : LocallyOfFiniteType p := quadrics_five_locallyOfFiniteType k
    letI : LocallyOfFiniteType Q.subschemeι := quadrics_cut_locallyOfFiniteType _
    letI : LocallyOfFiniteType D.subschemeι := quadrics_cut_locallyOfFiniteType _
    letI : LocallyOfFiniteType (Q.subschemeι ≫ p) := locallyOfFiniteType_comp _ _
    letI : LocallyOfFiniteType (D.subschemeι ≫ Q.subschemeι ≫ p) := locallyOfFiniteType_comp _ _
    obtain ⟨e,_⟩ := iteratedPresentation j F G ker
    letI : Nonempty D.subscheme := ⟨e.hom (Classical.choice (inferInstance : Nonempty X))⟩
    have rel := relativeDimension_of_isRelativeEffectiveCartierDivisor (Q.subschemeι ≫ p) 3
      (quadrics_first_relativeDimension F (quadric_ne_zero reg)) D
      ⟨cubicCut_cartier F G reg,flat_of_isField_stalk _ fun x =>
        isField_stalk_Spec_field k ((D.subschemeι ≫ Q.subschemeι ≫ p) x)⟩
    exact (IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph).trans
      (topologicalKrullDim_eq_of_relativeDimension _ rel)

theorem modelCanonicalCube {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 5)) [IsClosedImmersion j]
    [SmoothOfRelativeDimension 3 (j ≫ projToSpecCoeff k 5)] (F : polyGrading k 5 2) (G : polyGrading k 5 3)
    (reg : RegularPair F G) (ker : j.ker = pairIdeal F G) :
    Nonempty (canonicalBundle (j ≫ projToSpecCoeff k 5) ≅ cutTwist j (-1)) ∧
      ∃ hd : topologicalKrullDim X ≤ 3, selfIntersectionNumber k (j ≫ projToSpecCoeff k 5)
        (𝟙 X) 3 hd (cutTwist j 1) = 6 := by
  let d : Fin 2 → ℕ := ![2,3]
  let eqn : (i : Fin 2) → polyGrading k 5 (d i) :=
    Fin.cases F (Fin.cases G (fun i => Fin.elim0 i))
  have reg' : RingTheory.Sequence.IsRegular (MvPolynomial (Fin 6) k) (List.ofFn fun i => (eqn i).val) := by
    change RingTheory.Sequence.IsRegular _ [F.val,G.val]
    exact reg
  have ker' : j.ker = ⨆ i, equationIdeal (eqn i) := by
    apply ker.trans
    change equationIdeal F ⊔ equationIdeal G = _
    apply le_antisymm
    · exact sup_le (le_iSup (fun i => equationIdeal (eqn i)) (0 : Fin 2))
        (le_iSup (fun i => equationIdeal (eqn i)) (1 : Fin 2))
    · apply iSup_le
      intro i
      fin_cases i
      · exact le_sup_left
      · exact le_sup_right
  have pos (i : Fin 2) : 0 < d i := by fin_cases i <;> decide
  obtain ⟨⟨w⟩,hd,vol⟩ := completeIntersectionThreefold 2 d eqn j pos reg' ker'
  have ds : (∑ i, (d i : ℤ)) - (((2 : ℕ) : ℤ)+4) = -1 := by decide
  have dp : (∏ i, (d i : ℤ)) = 6 := by decide
  exact ⟨⟨w ≪≫ eqToIso (congrArg (cutTwist j) ds)⟩,hd,vol.trans dp⟩

end FanoThreefolds.PanelE.GenusFour

end

section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open ProjectiveSpectrum.Proj (twistingSheaf)
open FanoThreefolds.PanelG.RegularCut
universe u
namespace FanoThreefolds.PanelE.GenusFour
attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] cutBaseInvertible cutTwistInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
variable {k : Type u} [Field k]

theorem cubicTwistAmple (F : polyGrading k 5 2) :
    Scheme.Modules.IsAmple (quadricIdeal k F).subscheme (cutTwist (quadricIdeal k F).subschemeι 3) := by
  let P := AlgebraicGeometry.Proj (polyGrading k 5)
  let T : ℤ → P.Modules := twistingSheaf (polyGrading k 5)
  let cover := Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 5
  letI (n : ℤ) : Stacks.Ample.IsInvertibleModule P (T n) := cutBaseInvertible k 5 n
  obtain ⟨e⟩ := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.nonempty_tensorPowModule_iso_twistingSheaf
    (polyGrading k 5) cover 3
  let L := Stacks.Ample.tensorPowModule P (T 1) 3
  letI : Stacks.Ample.IsInvertibleModule P L := Stacks.Ample.isInvertibleModule_tensorPowModule P (T 1) 3
  have pos := Stacks.AmplePositivePower.isAmple_tensorPowModule_of_isAmple (X := P) (T 1) 3
    (by decide) (Stacks.ProjectiveSpace.isAmple_twistingSheaf_one k 5)
  exact Scheme.Modules.isAmple_modulePullback_of_isClosedImmersion (quadricIdeal k F).subschemeι (T 3)
    (Scheme.Modules.isAmple_of_iso e ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple P L).2 pos))

theorem cubicDivisorAmple (F : polyGrading k 5 2) (G : polyGrading k 5 3) (reg : RegularPair F G) :
    letI := cubicCut_cartier F G reg
    Scheme.Modules.IsAmple (quadricIdeal k F).subscheme (Stacks.Divisors.divisorSheaf (secondIdeal F G)) := by
  let Q := quadricIdeal k F
  let b : Form k 5 := ⟨3,G⟩
  let t := cutSection Q.subschemeι b
  let L := cutTwist Q.subschemeι 3
  letI := cubicCut_cartier F G reg
  let u := invertibleSheafIsoZeroSchemeOfIsRegularSection L t (cubicCut_regular F G reg)
  exact Scheme.Modules.isAmple_of_iso
    (u ≪≫ eqToIso (congrArg Stacks.Divisors.divisorSheaf (cutIdeal_eq_comap Q.subschemeι b))) (cubicTwistAmple F)

theorem cubicNeighbourhoodComplement (F : polyGrading k 5 2) (G : polyGrading k 5 3)
    (U : (quadricIdeal k F).subscheme.Opens)
    (contains : ((secondIdeal F G).support : Set (quadricIdeal k F).subscheme) ⊆ U) :
    ((U : Set (quadricIdeal k F).subscheme)ᶜ).Finite ∧
    ∀ x ∉ U, IsClosed ({x} : Set (quadricIdeal k F).subscheme) := by
  let Q := quadricIdeal k F
  let i := Q.subschemeι
  let p := projToSpecCoeff k 5
  let L := cutTwist i 3
  let t := (cutSection i (⟨3,G⟩ : Form k 5)).eval (op ⊤)
  let V := Stacks.NonvanishingOpen.nonvanishingOpen Q.subscheme L t
  let Z : Closeds Q.subscheme := ⟨(U : Set Q.subscheme)ᶜ,U.isOpen.isClosed_compl⟩
  have aff : IsAffineOpen V := Stacks.AmpleNonvanishingUniversallyClosed.isAffineOpen_nonvanishingOpen_of_isAmple
    L ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple _ L).1 (cubicTwistAmple F))
    (Stacks.SectionRingProjMorphism.ToSpecZero.universallyClosed_toSpecΓ (i ≫ p)) t
  refine quadrics_finite_closed_of_affine (i ≫ p) Z V aff ?_
  intro x hx
  apply (mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme L t x).2
  intro hz
  apply hx
  apply contains
  exact (congrArg (fun I : Q.subscheme.IdealSheafData => x ∈ I.support)
    (cutIdeal_eq_comap i (⟨3,G⟩ : Form k 5))).mp
      (Scheme.IdealSheafData.mem_supportSet_iff_mem_support.mp hz)

end FanoThreefolds.PanelE.GenusFour

end

section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.Picard (schemePullbackClass schemePullbackClass_comp schemePullbackClass_id)
open Stacks.SheafOfModules (pullbackPicardHom)
open Stacks.PuncturedSpectrumPicard
universe u
namespace FanoThreefolds.PanelE.GenusFour
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
variable {k : Type u} [Field k] [PerfectField k]

theorem cubicCutPicard (F : polyGrading k 5 2) (G : polyGrading k 5 3) (reg : RegularPair F G)
    (smooth : Smooth ((secondIdeal F G).subschemeι ≫ (quadricIdeal k F).subschemeι ≫ projToSpecCoeff k 5)) :
    Function.Surjective (schemePullbackClass (secondIdeal F G).subschemeι) := by
  let P := AlgebraicGeometry.Proj (polyGrading k 5)
  let Q := quadricIdeal k F
  let D := secondIdeal F G
  let p := projToSpecCoeff k 5
  let q := Q.subschemeι ≫ p
  have nz := quadric_ne_zero reg
  letI : IsProper q := inferInstanceAs (IsProper (Q.subschemeι ≫ projToSpecCoeff k 5))
  letI : LocallyOfFiniteType q :=
    @locallyOfFiniteType_comp _ _ _ _ _ (quadrics_cut_locallyOfFiniteType _) (quadrics_five_locallyOfFiniteType k)
  letI : IsLocallyNoetherian Q.subscheme := LocallyOfFiniteType.isLocallyNoetherian q
  letI : CompactSpace Q.subscheme := (quasiCompact_iff_compactSpace q).1 inferInstance
  letI : IsNoetherian Q.subscheme := ⟨⟩
  letI : Smooth (D.subschemeι ≫ q) := smooth
  letI hD : Stacks.Divisors.IsEffectiveCartierDivisor D := cubicCut_cartier F G reg
  have ext (U : Q.subscheme.Opens) (contains : (D.support : Set Q.subscheme) ⊆ U) :
      Function.Surjective (schemePullbackClass U.ι) := by
    obtain ⟨fin,closed⟩ := cubicNeighbourhoodComplement F G U contains
    apply quadrics_picard_fill_punctures U fin
    intro x hx
    obtain ⟨ci,hx4⟩ := quadrics_first_closed_stalk k F nz x (closed x hx)
    exact ⟨closed x hx,subsingleton_picardGroup_puncturedSpectrum_of_completeIntersection _ ci (le_of_eq hx4.symm)⟩
  letI : IsIntegral Q.subscheme := by
    have op : IsOpen {x : Q.subscheme | IsRegularLocalRing (Q.subscheme.presheaf.stalk x)} := by
      rw [← smoothAt_locus_eq_regular_locus k q]
      exact isOpen_smoothAt_locus q
    let U : Q.subscheme.Opens := ⟨_,op⟩
    have inc : (D.support : Set Q.subscheme) ⊆ U := fun x hx =>
      isRegularLocalRing_stalk_of_isEffectiveCartierDivisor_of_stalk D hD x hx
        (isRegularLocalRing_stalk_of_smooth_over_field (D.subschemeι ≫ q) _)
    have closed := (cubicNeighbourhoodComplement F G U inc).2
    have r1 : IsRegularInCodimension Q.subscheme 1 := by
      intro x low
      by_contra hx
      have hd := (quadrics_first_closed_stalk k F nz x (closed x hx)).2
      rw [hd] at low
      norm_num at low
    letI : IsNormal Q.subscheme := (isNormal_iff_hasPropertySk_two_and_isRegularInCodimension_one _).2
      ⟨quadrics_first_serre F nz 2,r1⟩
    letI : ConnectedSpace Q.subscheme := quadrics_first_connected F nz
    exact Stacks.Chow.isIntegral_of_connectedSpace_of_isNormal
  letI : IsVariety k q := ⟨⟩
  letI : IsProperVariety k q := ⟨⟩
  have hd : topologicalKrullDim Q.subscheme = 4 :=
    topologicalKrullDim_eq_of_relativeDimension q (quadrics_first_relativeDimension F nz)
  have lift : Function.Surjective (schemePullbackClass (D ^ (0+1)).subschemeι) := by
    intro c
    obtain ⟨M,free,base⟩ := quadrics_picard_lift_tower (quadrics_first_picard_vanishing F nz) D hD c
    exact quadrics_picard_extend_algebraization q D (cubicDivisorAmple F G reg)
      (quadrics_first_serre F nz 3) (by rw [hd]; norm_num) ext c M free base
  exact (congrArg (fun I : Q.subscheme.IdealSheafData => Function.Surjective (schemePullbackClass I.subschemeι))
    (pow_one D)).mp lift

theorem modelPicardRestriction {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 5)) [IsClosedImmersion j]
    (F : polyGrading k 5 2) (G : polyGrading k 5 3) (reg : RegularPair F G)
    (ker : j.ker = pairIdeal F G) (smooth : Smooth (j ≫ projToSpecCoeff k 5)) :
    Function.Surjective (pullbackPicardHom j) := by
  let Q := quadricIdeal k F
  let D := secondIdeal F G
  let p := projToSpecCoeff k 5
  let i := D.subschemeι ≫ Q.subschemeι
  letI : Smooth (j ≫ p) := smooth
  obtain ⟨e,tr⟩ := iteratedPresentation j F G ker
  have tri : e.hom ≫ i = j := tr
  have base : e.hom ≫ (i ≫ p) = j ≫ p := by rw [← Category.assoc,tri]
  have back : e.inv ≫ (j ≫ p) = i ≫ p := by rw [← base,e.inv_hom_id_assoc]
  have sd : Smooth (D.subschemeι ≫ Q.subschemeι ≫ p) := by
    rw [← Category.assoc]
    exact back ▸ (inferInstance : Smooth (e.inv ≫ (j ≫ p)))
  intro c
  obtain ⟨b,hb⟩ := cubicCutPicard F G reg sd (schemePullbackClass e.inv c)
  obtain ⟨a,ha⟩ := quadrics_first_picard_surjective F (quadric_ne_zero reg) b
  refine ⟨a,?_⟩
  rw [← schemePullbackClass_eq_pullbackPicardHom,← tri,← schemePullbackClass_comp]
  change schemePullbackClass e.hom (schemePullbackClass (D.subschemeι ≫ Q.subschemeι) a) = c
  rw [← schemePullbackClass_comp,ha,hb,schemePullbackClass_comp,e.hom_inv_id,schemePullbackClass_id]

end FanoThreefolds.PanelE.GenusFour

end

section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.SheafOfModules (pullbackPicardHom)
open FanoThreefolds.PanelG.RegularCut
universe u
namespace FanoThreefolds.PanelE.GenusFour
attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] cutBaseInvertible cutTwistInvertible
@[instance_reducible] noncomputable local instance constructionTensor (X : Scheme.{u}) : MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

private theorem hyperplanePicard {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 5))
    (sur : Function.Surjective (pullbackPicardHom j)) (s : X ⟶ Spec (.of k)) [IsProper s]
    (dim : topologicalKrullDim X ≤ 3)
    (hH : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf (cutTwist j 1))
    (cube : selfIntersectionNumber k s (𝟙 X) 3 dim (cutTwist j 1) = 6) :
    Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass (cutTwist j 1) hH)) := by
  classical
  let c := X.picardClass (cutTwist j 1) hH
  let f := (pullbackPicardHom j).comp (Stacks.PicardUFD.twistPicardHom k 5)
  have one : f 1 = c := Stacks.SheafOfModules.pullbackPicardHom_picardClass j _
    (Stacks.PicardUFD.isInvertible_twistingSheaf k 5 1)
  let B := picardIntersection k s (𝟙 X) 3 dim
  let v := B.toLinearMap (fun _ => c) 0
  have val : B (fun _ => c) = 6 := (picardIntersection_picardClass k s (𝟙 X) 3 dim
    (fun _ => cutTwist j 1)).trans cube
  have vc : v c = 6 := by simpa [v,MultilinearMap.toLinearMap_apply,Function.update_eq_self] using val
  constructor
  · intro a b h
    change a • c = b • c at h
    have eq : a * 6 = b * 6 := by simpa [map_zsmul,vc,zsmul_eq_mul] using congrArg v h
    omega
  · intro z
    obtain ⟨a,ha⟩ := sur z
    obtain ⟨n,rfl⟩ := Stacks.PicardUFD.twistPicardHom_surjective_general k 5 a
    refine ⟨n,?_⟩
    change n • c = z
    rw [←one]
    exact (DFunLike.congr_fun ((zmultiplesHom X.picardGroup).apply_symm_apply f) n).trans ha

set_option maxHeartbeats 1100000 in
theorem modelStatement_proved : ModelStatement.{u} := by
  classical
  intro k _ _ _ X j _ F G reg ker hs
  let p := projToSpecCoeff k 5
  let s := j ≫ p
  let H := cutTwist j 1
  let W := canonicalBundle s
  let A := sheafDual W
  obtain ⟨proj,integ,hd⟩ := modelGeometry j F G reg ker hs
  letI : Smooth s := hs
  letI : IsProjectiveVariety k s := proj
  letI : MMP.Mori.IsVariety k s := proj.toIsVariety
  letI : IsProper s := isProper_of_isProjectiveMorphism s proj.isProjective
  letI : IsIntegral X := integ
  letI : SmoothOfRelativeDimension 3 s := MMP.Intersection.smoothOfRelativeDimension_of_isVariety s 3 hd
  letI hH : Stacks.Ample.IsInvertibleModule X H := cutTwistInvertible j 1
  letI hW : Stacks.Ample.IsInvertibleModule X W := Stacks.Discriminant.isInvertible_relativeDifferentialForms s 3
  letI hA : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s hd
  obtain ⟨⟨w⟩,_,cube⟩ := modelCanonicalCube j F G reg ker
  let prod : W ⊗ H ≅ 𝟙_ X.Modules :=
    whiskerRightIso w H ≪≫ quadricsTwistProduct j (-1) 1 0 (by decide) ≪≫ quadricsTwistZero j
  let anti : A ≅ H :=
    (Stacks.SheafOfModules.Invertible.tensorInverseIsoDualSheaf X.presheaf X.ringCatSheaf.2 W H prod).symm
  let P := AlgebraicGeometry.Proj (polyGrading k 5)
  let O1 : P.Modules := twistingSheaf (polyGrading k 5) 1
  have amp : Scheme.Modules.IsAmple X H := Scheme.Modules.isAmple_modulePullback_of_isClosedImmersion j O1
    ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple P O1).2 (Stacks.ProjectiveSpace.isAmple_twistingSheaf_one k 5))
  have vol : selfIntersectionNumber k s (𝟙 X) 3 hd.le A = 6 :=
    (intersectionNumber_eq_of_forall_iso k s (𝟙 X) 3 hd.le (fun _ => A) (fun _ => H) (fun _ => ⟨anti⟩)).trans cube
  let h := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ H).2 hH
  let a := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 hA
  have same : X.picardClass A a = X.picardClass H h := (X.picardClass_eq_iff A H a h).2 ⟨anti⟩
  have gen := hyperplanePicard j (modelPicardRestriction j F G reg ker hs) s hd.le h cube
  obtain ⟨C⟩ := exists_properCurve_of_dim_three s hd
  refine ⟨proj,hs,integ,hd,inferInstanceAs (IsProper s),hH,hW,hA,⟨w⟩,⟨anti⟩,amp,
    Scheme.Modules.isAmple_of_iso anti.symm amp,cube,vol,?_,(modelSectionRanks j F G reg ker).2,
    ?_,h,gen,picardNumber_one_of_ample_picardGenerator s H C amp gen.2,?_⟩
  · intro g
    rw [vol]
    omega
  · exact (funext (pullbackGlobalSections_eq_pullbackSectionTop j O1)).symm ▸
      modelSections j F G reg ker 1 (by decide)
  · refine ⟨⟨by decide,X.picardClass H h,same.trans (one_zsmul _).symm⟩,?_⟩
    rintro n ⟨_,L,root⟩
    obtain ⟨m,hm⟩ := gen.2 L
    change m • X.picardClass H h = L at hm
    apply Int.le_of_dvd (by decide : 0 < (1 : ℤ))
    refine ⟨m,gen.1 ?_⟩
    change (1 : ℤ) • X.picardClass H h = (n*m) • X.picardClass H h
    rw [one_zsmul,mul_zsmul,hm,←root,same]

end FanoThreefolds.PanelE.GenusFour

end

