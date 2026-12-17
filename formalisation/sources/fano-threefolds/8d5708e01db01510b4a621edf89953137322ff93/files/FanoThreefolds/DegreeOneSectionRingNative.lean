import StacksFrontier.AlgebraicGeometry.Curves.GenusOne.SectionRingData
import StacksFrontier.AlgebraicGeometry.Constructions.ProjChartPullbackCotensorator
import StacksFrontier.AlgebraicGeometry.Constructions.ProjTripleClassifyingMorphism
import StacksFrontier.AlgebraicGeometry.Constructions.GeneratingSectionsRestrict

/-!
UNCOMPILED narrow namespace transplant for coordinator review.
Source: projects/del-pezzo/lean/DelPezzo/CastelnuovoGradedRestriction.lean
Source SHA-256: 1bd3acd885203596060c317f8e5bc7aa5bb3956c9518950ceb0e6da8ed4c26a8

The source module is entirely generic geometric pullback of graded sections.
Only the namespace and this explanatory header are changed. No sibling import
or dependency-pin change is introduced. This is NOT a new verification result.
The actual algebra homomorphism and every degree are constructed; no model
recognition conclusion is assumed. All compilers remain coordinator-owned.
-/

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.GenusOne (gradingK gradingKEquivSections)
open Stacks.GradedSections (sectionRing powSections)
open Stacks.TensorPowers (natTensorPow)
open Stacks.SectionProduct (globalSection)
open Stacks.AlgebraicGeometry.ProjChartFromRatios (mulSections mulSections_globalSection)
open Stacks.AlgebraicGeometry.ProjChartRatioPullback (pullbackNatTensorPowIso pullSection)
open Stacks.AmplePullbackPart1 (natTensorPowCongr)
open Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections (baseRingHom)
open scoped DirectSum

universe u

namespace FanoThreefolds.DegreeOneResume.NativeGradedRestriction

noncomputable section

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory Stacks.SectionRingGeometric.schemeBraidedCategory
  Stacks.SectionRingGeometric.schemePreadditive Stacks.SectionRingGeometric.schemeTensorRightAdditive
  Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections.sectionAlgebra
  Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections.globalSectionsModule

variable {k : Type u} [Field k] {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
variable (i : Y ⟶ X) (hi : i ≫ (X ↘ Spec (.of k)) = Y ↘ Spec (.of k))
variable (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L]
variable (N : Y.Modules) [Stacks.Ample.IsInvertibleModule Y N]
variable (e : (Scheme.Modules.pullback i).obj L ≅ N)

/-- Pull a section back and apply the specified identification of the line bundles in degree n. -/
def onSections (n : ℕ) : Γ(natTensorPow L n, ⊤) →ₗ[k] Γ(natTensorPow N n, ⊤) where
  toFun x := (natTensorPowCongr e n).hom.app ⊤ (pullSection i L n x)
  map_add' x y := by simp only [pullSection, map_add]
  map_smul' a x := by
    let r := Stacks.AlgebraicGeometry.GeneratingSectionsRestrict.pullbackSectionsₗ k i (natTensorPow L n) hi
    let j := (pullbackNatTensorPowIso i L n).symm ≪≫ natTensorPowCongr e n
    change j.hom.app ⊤ (r (a • x)) = a • j.hom.app ⊤ (r x)
    rw [map_smul]
    exact Scheme.Modules.Hom.app_smul j.hom (baseRingHom k Y a) (r x)

/-- The section maps preserve the actual tensor product in every pair of degrees. -/
theorem onSections_mul {n m : ℕ} (s : Γ(natTensorPow L n, ⊤)) (t : Γ(natTensorPow L m, ⊤)) :
    onSections i hi L N e (n+m) (mulSections L s t) =
      mulSections N (onSections i hi L N e n s) (onSections i hi L N e m t) := by
  change (natTensorPowCongr e (n+m)).hom.app ⊤ (pullSection i L (n+m) _) = _
  rw [Stacks.AlgebraicGeometry.ProjChartPullbackCotensorator.pullSection_mulSections,
    Stacks.AlgebraicGeometry.ProjTripleClassifying.mulSections_natTensorPowCongr]
  rfl

private theorem sections_of_homogeneous (n : ℕ) (s : powSections L n) :
    gradingKEquivSections L k n ⟨DirectSum.of (powSections L) n s, ⟨s,rfl⟩⟩ =
      globalSection X _ s :=
  congrArg (globalSection X _) ((Stacks.ExternalGrading.summandEquiv (powSections L) n).symm_apply_apply s)

/-- Homogeneous multiplication is the tensor product of the corresponding sections. -/
theorem sections_of_product {m n : ℕ} (a : gradingK L k m) (b : gradingK L k n) :
    gradingKEquivSections L k (m+n) ⟨a.1 * b.1, SetLike.mul_mem_graded a.2 b.2⟩ =
      mulSections L (gradingKEquivSections L k m a) (gradingKEquivSections L k n b) := by
  obtain ⟨_,s,rfl⟩ := a
  obtain ⟨_,t,rfl⟩ := b
  have hs : DirectSum.of (powSections L) m s ∈ gradingK L k m := ⟨s,rfl⟩
  have ht : DirectSum.of (powSections L) n t ∈ gradingK L k n := ⟨t,rfl⟩
  rw [show (⟨_, SetLike.mul_mem_graded hs ht⟩ : gradingK L k (m+n)) =
      ⟨_, ⟨Stacks.GradedSections.mul s t,rfl⟩⟩ from Subtype.ext (Stacks.SectionProduct.of_mul_of L m n s t)]
  rw [sections_of_homogeneous, sections_of_homogeneous, sections_of_homogeneous, mulSections_globalSection]

/-- The natural restriction as a linear map between the two homogeneous components. -/
def onGrade (n : ℕ) : gradingK L k n →ₗ[k] gradingK N k n :=
  (gradingKEquivSections N k n).symm.toLinearMap.comp
    ((onSections i hi L N e n).comp (gradingKEquivSections L k n).toLinearMap)

private theorem grade_apply (n : ℕ) (x : gradingK L k n) :
    gradingKEquivSections N k n (onGrade i hi L N e n x) =
      onSections i hi L N e n (gradingKEquivSections L k n x) :=
  (gradingKEquivSections N k n).apply_symm_apply _

private theorem grade_mul {n m : ℕ} (a : gradingK L k n) (b : gradingK L k m) :
    (onGrade i hi L N e (n+m) ⟨a.1*b.1,SetLike.mul_mem_graded a.2 b.2⟩).1 =
      (onGrade i hi L N e n a).1 * (onGrade i hi L N e m b).1 := by
  let A := onGrade i hi L N e n a
  let B := onGrade i hi L N e m b
  have hgrade :
      onGrade i hi L N e (n+m) ⟨a.1*b.1,SetLike.mul_mem_graded a.2 b.2⟩ =
        ⟨A.1*B.1,SetLike.mul_mem_graded A.2 B.2⟩ := by
    dsimp only [A,B]
    apply (gradingKEquivSections N k (n+m)).injective
    rw [grade_apply,sections_of_product,onSections_mul,sections_of_product,grade_apply,grade_apply]
  exact congrArg (fun v : gradingK N k (n+m) => v.1) hgrade

/-- Graded restriction on the two actual section algebras. Surjectivity in degree zero
is enough for unitality; on the surface and its integral anticanonical member both
degree-zero spaces are the original field. -/
theorem exists_sectionAlgHom (hzero : Function.Surjective (onGrade i hi L N e 0)) :
    ∃ φ : sectionRing L →ₐ[k] sectionRing N, ∀ n (x : gradingK L k n),
      φ x.1 = (onGrade i hi L N e n x).1 := by
  let f (n : ℕ) := (gradingK N k n).subtype.comp (onGrade i hi L N e n)
  let u : gradingK N k 0 := ⟨1, SetLike.one_mem_graded (gradingK N k)⟩
  let v : gradingK L k 0 := ⟨1, SetLike.one_mem_graded (gradingK L k)⟩
  obtain ⟨x,hx⟩ := hzero u
  have hu : onGrade i hi L N e 0 v = u := by
    apply Subtype.ext
    have hm := grade_mul i hi L N e v x
    have he : (⟨v.1*x.1,SetLike.mul_mem_graded v.2 x.2⟩ : gradingK L k 0) = x :=
      Subtype.ext (one_mul x.1)
    rw [he,hx] at hm
    change 1 = (onGrade i hi L N e 0 v).1 * 1 at hm
    exact (mul_one _).symm.trans hm.symm
  let F := DirectSum.toAlgebra k (fun n => gradingK L k n) f
    (show f 0 _ = 1 from congrArg Subtype.val hu)
    (fun {n m} a b => grade_mul i hi L N e a b)
  refine ⟨F.comp (DirectSum.decomposeAlgEquiv (gradingK L k)).toAlgHom, fun n x => ?_⟩
  change F (DirectSum.decompose (gradingK L k) x.1) = _
  rw [DirectSum.decompose_coe]
  exact DirectSum.toAddMonoid_of (fun n => (f n).toAddMonoidHom) n x

end

end FanoThreefolds.DegreeOneResume.NativeGradedRestriction
