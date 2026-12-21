import DelPezzo.CastelnuovoGradedRestriction
import DelPezzo.CastelnuovoSexticInterface
import StacksFrontier.AlgebraicGeometry.Variety.Curve.NonpositiveDegreeSection
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open CategoryTheory AlgebraicGeometry
open Stacks.GradedSections (sectionRing)
open AlgebraicGeometry.GenusOne (gradingK gradingKEquivSections)
open Stacks.TensorPowers (natTensorPow)
open Stacks.NonvanishingOpen (nonvanishingOpen)
open Stacks.AlgebraicGeometry.ProjChartFromRatios (mulSections nonvanishingOpen_mulSections)

universe u

namespace DelPezzo

/-- Exactness of a complex of three section spaces from the geometric injection,
surjection and equality of the three finite dimensions. -/
theorem range_eq_ker_of_section_dimensions {k U V W : Type*} [Field k]
    [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [Module.Finite k V] (f : U →ₗ[k] V) (g : V →ₗ[k] W) (hi : Function.Injective f)
    (hs : Function.Surjective g) (hfg : ∀ u, g (f u) = 0)
    (hd : Module.finrank k V = Module.finrank k U + Module.finrank k W) :
    LinearMap.range f = LinearMap.ker g := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨u, rfl⟩
    exact hfg u
  · have he := g.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hs, finrank_top] at he
    rw [LinearMap.finrank_range_of_inj hi]
    omega

noncomputable section

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory Stacks.SectionRingGeometric.schemeBraidedCategory
  Stacks.SectionRingGeometric.schemePreadditive Stacks.SectionRingGeometric.schemeTensorRightAdditive
  Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections.sectionAlgebra
  Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections.globalSectionsModule

/-- Nonzero homogeneous tensor sections have nonzero product on any integral scheme.
Their nonvanishing opens intersect by irreducibility. -/
theorem mulSections_ne_zero_of_integral {X : Scheme.{u}} [IsIntegral X] (L : X.Modules)
    [Stacks.Ample.IsInvertibleModule X L] {n m : ℕ}
    (s : Γ(natTensorPow L n, ⊤)) (t : Γ(natTensorPow L m, ⊤)) (hs : s ≠ 0) (ht : t ≠ 0) :
    mulSections L s t ≠ 0 := by
  let nv (d : ℕ) (v : Γ(natTensorPow L d, ⊤)) :=
    nonvanishingOpen X (natTensorPow L d) v
  have hn (d : ℕ) (v : Γ(natTensorPow L d, ⊤)) (h : v ≠ 0) : (nv d v : Set X).Nonempty := by
    letI := Stacks.SectionProduct.isInvertibleModule_natTensorPow L d
    have ho := nonempty_nonvanishingLocus_of_ne_zero (natTensorPow L d) v h
    rw [nonvanishingLocus_sectionsOfTop_eq] at ho
    exact ho
  have inter := (nv n s).isOpen.dense (hn n s hs) |>.inter_open_nonempty _ (nv m t).isOpen (hn m t ht)
  intro h
  have he := nonvanishingOpen_mulSections L s t
  rw [h] at he
  have ze : nonvanishingOpen X (natTensorPow L (n+m)) 0 = ⊥ := by
    apply TopologicalSpace.Opens.ext
    rw [Stacks.NonvanishingOpen.coe_nonvanishingOpen, Stacks.Ample.nonvanishingLocus_zero]
    rfl
  obtain ⟨x, hxt, hxs⟩ := inter
  have hx : x ∈ nonvanishingOpen X (natTensorPow L (n+m)) 0 := by
    rw [he]
    exact ⟨hxs, hxt⟩
  rw [ze] at hx
  exact hx

namespace GradedRestriction

variable {k : Type u} [Field k] {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
variable (i : Y ⟶ X) (hi : i ≫ (X ↘ Spec (.of k)) = Y ↘ Spec (.of k))
variable (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L]
variable (N : Y.Modules) [Stacks.Ample.IsInvertibleModule Y N]
variable (e : (Scheme.Modules.pullback i).obj L ≅ N)

/-- A product of two nonzero homogeneous elements of the geometric section algebra is nonzero. -/
theorem grade_mul_ne_zero [IsIntegral X] {n m : ℕ}
    (a : gradingK L k n) (b : gradingK L k m) (ha : a ≠ 0) (hb : b ≠ 0) :
    a.1 * b.1 ≠ 0 := by
  intro h
  have hz : (⟨a.1 * b.1, SetLike.mul_mem_graded a.2 b.2⟩ : gradingK L k (n+m)) = 0 :=
    Subtype.ext h
  have ht := (mulSections_ne_zero_of_integral L _ _ ((gradingKEquivSections L k n).map_ne_zero_iff.mpr ha)
    ((gradingKEquivSections L k m).map_ne_zero_iff.mpr hb))
  apply ht
  rw [← sections_of_product, hz, map_zero]

/-- A surjective restriction with the hyperplane dimension recurrence has a single
regular homogeneous generator of its kernel. All dimensions here concern the actual
global sections of the tensor powers. -/
theorem exists_hyperplaneRestriction [IsIntegral X]
    (finite : ∀ n, Module.Finite k (gradingK L k n))
    (surj : ∀ n, Function.Surjective (onGrade i hi L N e n))
    (zeroX : Module.finrank k (gradingK L k 0) = 1)
    (zeroY : Module.finrank k (gradingK N k 0) = 1)
    (dims : ∀ n, Module.finrank k (gradingK L k (n+1)) =
      Module.finrank k (gradingK L k n) + Module.finrank k (gradingK N k (n+1))) :
    Nonempty (WeightedSextic.HyperplaneRestriction (gradingK L k) (gradingK N k)) := by
  classical
  obtain ⟨φ, hf⟩ := exists_sectionAlgHom i hi L N e (surj 0)
  let π := onGrade i hi L N e
  have hk (n : ℕ) : Module.finrank k (LinearMap.ker (π n)) +
      Module.finrank k (gradingK N k n) = Module.finrank k (gradingK L k n) := by
    letI := finite n
    have ht := (π n).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (surj n), finrank_top] at ht
    omega
  have pos : 0 < Module.finrank k (LinearMap.ker (π 1)) := by
    have ker_dim := hk 1
    have step : Module.finrank k (gradingK L k 1) = 1 + Module.finrank k (gradingK N k 1) := by
      simpa only [Nat.zero_add, zeroX] using dims 0
    omega
  letI := Module.nontrivial_of_finrank_pos pos
  obtain ⟨v, hv⟩ := exists_ne (0 : LinearMap.ker (π 1))
  let r : gradingK L k 1 := v.1
  have hn : r ≠ 0 := fun h => hv (Subtype.ext h)
  have hr : φ r.1 = 0 := (hf 1 r).trans (congrArg Subtype.val v.property)
  let times (n : ℕ) : gradingK L k n →ₗ[k] gradingK L k (n+1) :=
    { toFun := fun a => ⟨a.1*r.1, SetLike.mul_mem_graded a.2 r.2⟩
      map_add' := fun a b => Subtype.ext (add_mul a.1 b.1 r.1)
      map_smul' := fun c a => Subtype.ext (smul_mul_assoc c a.1 r.1) }
  have inj (n : ℕ) : Function.Injective (times n) := by
    apply (LinearMap.ker_eq_bot.mp ·)
    apply LinearMap.ker_eq_bot'.mpr
    intro a ha
    by_contra an
    exact grade_mul_ne_zero L a r an hn (congrArg Subtype.val ha)
  refine ⟨⟨φ,r.1,r.2,hr,?_,?_,?_,?_,?_⟩⟩
  · intro n a ha
    rw [hf n ⟨a,ha⟩]
    exact (π n ⟨a,ha⟩).2
  · intro n b hb
    obtain ⟨a, ha⟩ := surj n ⟨b,hb⟩
    exact ⟨a.1,a.2,(hf n a).trans (congrArg Subtype.val ha)⟩
  · intro n a ha h
    have h' : times n ⟨a,ha⟩ = 0 := Subtype.ext ((mul_comm a r.1).trans h)
    exact congrArg Subtype.val (inj n (h'.trans (map_zero (times n)).symm))
  · intro a ha h
    letI := finite 0
    have dim0 : Module.finrank k (LinearMap.ker (π 0)) = 0 := by have := hk 0; omega
    letI : Subsingleton (LinearMap.ker (π 0)) := Module.finrank_zero_iff.mp dim0
    have hker : (⟨a,ha⟩ : gradingK L k 0) ∈ LinearMap.ker (π 0) :=
      Subtype.ext ((hf 0 ⟨a,ha⟩).symm.trans h)
    have he := Subsingleton.elim (⟨_,hker⟩ : LinearMap.ker (π 0)) 0
    exact congrArg (fun v : LinearMap.ker (π 0) => v.1.1) he
  · intro n a ha h
    letI := finite (n+1)
    have he := range_eq_ker_of_section_dimensions (times n) (π (n+1))
      (inj n) (surj (n+1)) (fun b => by
        apply Subtype.ext
        rw [← hf (n+1)]
        change φ (b.1 * r.1) = 0
        rw [map_mul,hr,mul_zero]) (dims n)
    have hm : (⟨a,ha⟩ : gradingK L k (n+1)) ∈ LinearMap.ker (π (n+1)) :=
      Subtype.ext ((hf (n+1) ⟨a,ha⟩).symm.trans h)
    obtain ⟨b,hb⟩ := he.symm ▸ hm
    exact ⟨b.1,b.2,(congrArg Subtype.val hb).symm.trans (mul_comm b.1 r.1)⟩

end GradedRestriction

end

end DelPezzo
