import FanoThreefolds.APILowGenusRingsTarget
import FanoThreefolds.DegreeOneSectionRingBridge
import FanoThreefolds.LowGenusFormRestriction
import StacksFrontier.AlgebraicGeometry.TwistTensor.UniversalVeroneseSections
import StacksFrontier.AlgebraicGeometry.GlobalSectionsOverField.Basic
import StacksFrontier.AlgebraicGeometry.Constructions.ProjConeChart

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (degreeSection twistingSheaf)
open AlgebraicGeometry.GenusOne (gradingK gradingKEquivSections)
open Stacks.GradedSections (sectionRing)
open Stacks.TensorPowers (natTensorPow)
open Stacks.AlgebraicGeometry.ProjChartFromRatios (mulSections)
open Stacks.AlgebraicGeometry.ProjChartRatioPullback
  (pullbackNatTensorPowIso pullSection pullbackSectionHom_top)
open Stacks.AlgebraicGeometry.ProjDegreeOpenUniversalTriple (universalVeroneseSections)
open Stacks.AlgebraicGeometry.ProjTwistTensorPowDegreeOpen (thetaNat)
open Stacks.AlgebraicGeometry.ProjDegreeOneRepresents
open Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections (baseRingHom)
open Stacks.AlgebraicGeometry.GeneratingSectionsRestrict (pullbackGlobalSections_eq_pullbackGlobalSection)
open FanoThreefolds.PanelG.RegularCut
open FanoThreefolds.DegreeOneResume.NativeGradedRestriction

universe u
namespace FanoThreefolds.PanelE.API20261207
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra cutBaseInvertible cutTwistInvertible
  Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory Stacks.SectionRingGeometric.schemeBraidedCategory
  Stacks.SectionRingGeometric.schemePreadditive Stacks.SectionRingGeometric.schemeTensorRightAdditive
  Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections.sectionAlgebra
  Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections.globalSectionsModule
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X : Scheme.{u}} {N : ℕ}
  (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k N))

/-- Identify the two scalar restrictions on the same group of global sections. -/
def sectionsOverFieldEquiv (p : X ⟶ Spec (.of k)) (L : X.Modules) :
    letI : X.Over (Spec (.of k)) := ⟨p⟩
    globalSectionsOverField k p L ≃ₗ[k] Γ(L, ⊤) := by
  letI : X.Over (Spec (.of k)) := ⟨p⟩
  refine { toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
           map_add' := fun _ _ => rfl, map_smul' := ?_ }
  intro a v
  let act (b : Γ(X, ⊤)) (x : Γ(L, ⊤)) : Γ(L, ⊤) := b • x
  change act (((Scheme.ΓSpecIso (.of k)).inv ≫ p.appLE ⊤ ⊤ (by simp)).hom a) v =
    act (((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop).hom a) v
  rw [Stacks.AlgebraicGeometry.ProjChartSections.appLE_top_top]

/-- In each degree the section of a homogeneous polynomial is its actual pulled-back
section, transported by the tensor power comparison for the supplied polarization. -/
theorem exists_multiplicative_form_comparison (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    (pol : cutTwist j 1 ≅ A) :
    ∃ E : ∀ n : ℕ, cutTwist j (n : ℤ) ≅ natTensorPow A n,
      ∀ (m n : ℕ) (a : polyGrading k N m) (b : polyGrading k N n),
        (E (m+n)).hom.app ⊤ (LowGenus.restrictForms j (m+n)
            ⟨a.val*b.val, SetLike.mul_mem_graded a.2 b.2⟩) =
          mulSections A ((E m).hom.app ⊤ (LowGenus.restrictForms j m a))
            ((E n).hom.app ⊤ (LowGenus.restrictForms j n b)) := by
  let G := polyGrading k N
  let U := AlgebraicGeometry.Proj.degreeOpen G 1
  have top : U = ⊤ := degreeOpen_one_eq_top G
    (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin (N+1)) k)
  obtain ⟨h, tri⟩ := exists_toProj_eq G top j
  change h ≫ U.ι = j at tri
  subst j
  let L := cutTwist U.ι 1
  letI : U.toScheme.Over (Spec (.of k)) := ⟨U.ι ≫ projToSpecCoeff k N⟩
  letI : X.Over (Spec (.of k)) := ⟨h ≫ U.ι ≫ projToSpecCoeff k N⟩
  let e : (Scheme.Modules.pullback h).obj L ≅ A :=
    (Scheme.Modules.pullbackComp h U.ι).app (twistingSheaf G 1) ≪≫ pol
  let transport (n : ℕ) := (pullbackNatTensorPowIso h L n).symm ≪≫
    Stacks.AmplePullbackPart1.natTensorPowCongr e n
  let readTwist (n : ℕ) : cutTwist U.ι (n : ℤ) ≅ natTensorPow L n :=
    eqToIso (congrArg (fun d : ℕ => cutTwist U.ι (d : ℤ)) (Nat.mul_one n).symm) ≪≫
      (thetaNat G 1 n).symm
  let E (n : ℕ) := ((Scheme.Modules.pullbackComp h U.ι).app (twistingSheaf G (n : ℤ))).symm ≪≫
    (Scheme.Modules.pullback h).mapIso (readTwist n) ≪≫ transport n
  let input {n : ℕ} (a : polyGrading k N n) : G (n*1) := ⟨a.val, by simpa only [Nat.mul_one] using a.2⟩
  have reindex {d d' : ℕ} (eq : d = d') (a : G d) :
      (eqToIso (congrArg (fun n : ℕ => cutTwist U.ι (n : ℤ)) eq)).hom.app ⊤
        (pullbackGlobalSections U.ι (twistingSheaf G (d : ℤ)) (degreeSection G d a)) =
      pullbackGlobalSections U.ι (twistingSheaf G (d' : ℤ)) (degreeSection G d' ⟨a.val, eq ▸ a.2⟩) := by
    subst d'; rfl
  let ψ := universalVeroneseSections G 1
  have comp (n : ℕ) (a : polyGrading k N n) :
      (E n).hom.app ⊤ (LowGenus.restrictForms (h ≫ U.ι) n a) =
        onSections h (k := k) rfl L A e n (ψ.toFun n (input a)) := by
    let T := twistingSheaf G (n : ℤ)
    let v := degreeSection G n a
    let z := pullbackGlobalSections U.ι T v
    have two : ((Scheme.Modules.pullbackComp h U.ι).app T).inv.app ⊤
        (pullbackSectionTop (h ≫ U.ι) T v) = pullbackGlobalSections h _ z := by
      rw [← pullbackGlobalSections_eq_pullbackSectionTop, ← pullbackGlobalSections_comp_hom]
      exact Scheme.Modules.app_inv_app _ _ _
    change (transport n).hom.app ⊤ (((Scheme.Modules.pullback h).map (readTwist n).hom).app ⊤
      (((Scheme.Modules.pullbackComp h U.ι).app T).inv.app ⊤ (pullbackSectionTop (h ≫ U.ι) T v))) = _
    rw [two, ← pullbackGlobalSections_natural]
    have read : (readTwist n).hom.app ⊤ z = ψ.toFun n (input a) := by
      apply congrArg ((thetaNat G 1 n).inv.app ⊤)
      exact (reindex (Nat.mul_one n).symm a).trans
        (pullbackGlobalSections_eq_pullbackGlobalSection U.ι (twistingSheaf G ((n*1 : ℕ) : ℤ)) _)
    rw [read]
    apply congrArg ((transport n).hom.app ⊤)
    exact (pullbackGlobalSections_eq_pullbackGlobalSection h _ _).trans
      (pullbackSectionHom_top h _ _).symm
  refine ⟨E, fun m n a b => ?_⟩
  rw [comp, comp, comp, ψ.map_mul m n (input a) (input b) _ rfl]
  exact onSections_mul h (k := k) rfl L A e (ψ.toFun m (input a)) (ψ.toFun n (input b))

/-- Assemble the linear section restrictions using their multiplication in the tensor algebra. -/
theorem exists_form_algHom (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    (pol : cutTwist j 1 ≅ A) (zeroOnto : Function.Surjective (LowGenus.restrictForms j 0)) :
    letI : X.Over (Spec (.of k)) := ⟨j ≫ projToSpecCoeff k N⟩
    ∃ (φ : MvPolynomial (Fin (N+1)) k →ₐ[k] sectionRing A)
      (E : ∀ n : ℕ, cutTwist j (n : ℤ) ≅ natTensorPow A n), ∀ n (a : polyGrading k N n),
        φ a.val = ((gradingKEquivSections A k n).symm ((E n).hom.app ⊤ (LowGenus.restrictForms j n a))).val := by
  letI : X.Over (Spec (.of k)) := ⟨j ≫ projToSpecCoeff k N⟩
  obtain ⟨E, mul⟩ := exists_multiplicative_form_comparison j A pol
  let piece (n : ℕ) : polyGrading k N n →ₗ[k] gradingK A k n :=
    (gradingKEquivSections A k n).symm.toLinearMap.comp
      ((sectionsOverFieldEquiv (j ≫ projToSpecCoeff k N) _).toLinearMap.comp
        ((globalSectionsOverFieldMap k (j ≫ projToSpecCoeff k N) (E n).hom).hom.comp (LowGenus.restrictForms j n)))
  have read (n : ℕ) (a : polyGrading k N n) : gradingKEquivSections A k n (piece n a) =
      (E n).hom.app ⊤ (LowGenus.restrictForms j n a) :=
    (gradingKEquivSections A k n).apply_symm_apply _
  have mult {m n} (a : polyGrading k N m) (b : polyGrading k N n) :
      (piece (m+n) ⟨a.val*b.val, SetLike.mul_mem_graded a.2 b.2⟩).val = (piece m a).val * (piece n b).val := by
    let x := piece m a
    let y := piece n b
    have eq : piece (m+n) ⟨a.val*b.val, SetLike.mul_mem_graded a.2 b.2⟩ =
        ⟨x.val*y.val,SetLike.mul_mem_graded x.2 y.2⟩ := by
      apply (gradingKEquivSections A k _).injective
      rw [sections_of_product A x y]
      dsimp only [x,y]
      rw [read,read,read]
      exact mul m n a b
    exact congrArg Subtype.val eq
  have onto : Function.Surjective (piece 0) := by
    intro y
    obtain ⟨a,ha⟩ := zeroOnto ((E 0).inv.app ⊤ (gradingKEquivSections A k 0 y))
    exact ⟨a,(gradingKEquivSections A k 0).injective ((read 0 a).trans
      ((congrArg ((E 0).hom.app ⊤) ha).trans (Scheme.Modules.app_inv_app (E 0).symm ⊤ _)))⟩
  obtain ⟨a,ha⟩ := onto ⟨1,SetLike.one_mem_graded (gradingK A k)⟩
  let f (n : ℕ) := (gradingK A k n).subtype.comp (piece n)
  have unit : f 0 (1 : polyGrading k N 0) = 1 := by
    let one : polyGrading k N 0 := ⟨1,SetLike.one_mem_graded _⟩
    have hm := mult one a
    have eq : (⟨one.val*a.val,
        SetLike.mul_mem_graded one.2 a.2⟩ : polyGrading k N (0+0)) = a :=
      Subtype.ext (one_mul a.val)
    rw [eq,ha] at hm
    change 1 = (piece 0 1).val * 1 at hm
    exact (mul_one _).symm.trans hm.symm
  let F := DirectSum.toAlgebra k (fun n => polyGrading k N n) f unit (fun a b => mult a b)
  refine ⟨F.comp (DirectSum.decomposeAlgEquiv (polyGrading k N)).toAlgHom,E,fun n a => ?_⟩
  change F (DirectSum.decompose (polyGrading k N) a.val) = _
  rw [DirectSum.decompose_coe]
  exact (DirectSum.toAddMonoid_of (fun n => (f n).toAddMonoidHom) n a).trans
    (congrArg Subtype.val ((gradingKEquivSections A k n).eq_symm_apply.mpr (read n a)))

end
end FanoThreefolds.PanelE.API20261207
