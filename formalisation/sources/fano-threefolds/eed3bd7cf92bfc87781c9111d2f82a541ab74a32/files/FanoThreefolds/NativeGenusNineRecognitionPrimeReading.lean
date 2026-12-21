import FanoThreefolds.NativeGenusNineRecognitionDivisorReading
import FanoThreefolds.PanelEAnticanonicalSectionCurve

open AlgebraicGeometry CategoryTheory MonoidalCategory TopologicalSpace Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.Ample (nonvanishingLocus)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open FanoThreefolds.PanelG.RegularCut (cutTwist equationIdeal)
open FanoThreefolds.PanelB.LinearSection (One)

universe u v w
namespace FanoThreefolds.PanelE.GenusNineRecognition
open GenusBound GenusBound.Point GenusBound.Products LowGenus Sym

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
attribute [local instance] recognitionDivisorInvertible
attribute [local instance] PanelG.RegularCut.cutBaseInvertible PanelG.RegularCut.cutTwistInvertible
@[instance_reducible] noncomputable local instance memberDivisionTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X Y : Scheme.{u}} {m : ℕ}

section Algebra

variable {V : Type v} [AddCommGroup V] [Module k V]
  {W : Type w} [AddCommGroup W] [Module k W]
  {D : Type*} [CommRing D] [Algebra k D]

/-- Restriction to the prime divisor of a section, in degrees one and two.
The division assertion uses the actual multiplication of sections. -/
structure PrimeReading (μ : V →ₗ[k] V →ₗ[k] W) (z : V) (A : V →ₗ[k] D)
    (B : W →ₗ[k] D) : Prop where
  kernel : LinearMap.ker A = Submodule.span k {z}
  prod : ∀ x y, B (μ x y) = A x * A y
  divide : ∀ w, B w = 0 → ∃ t, μ t z = w

theorem PrimeReading.vanish {μ : V →ₗ[k] V →ₗ[k] W} {z : V}
    {A : V →ₗ[k] D} {B : W →ₗ[k] D} (pr : PrimeReading μ z A B) : A z = 0 :=
  LinearMap.mem_ker.mp (pr.kernel.ge (Submodule.subset_span rfl))

end Algebra

set_option maxHeartbeats 850000 in
theorem divisor_reading [IsAlgClosed k] [CharZero k]
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s] (dim : topologicalKrullDim X = 3)
    (H : X.Modules) [inv : Stacks.Ample.IsInvertibleModule X H]
    (anti : H ≅ sheafDual (canonicalBundle s)) (ample : Scheme.Modules.IsAmple X H)
    (gen : Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H inv)))
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k m)) [IsClosedImmersion j]
    (ci : CompletePolarization s j) (pol : cutTwist j 1 ≅ H)
    {r : Seven k →ₗ[k] PlaneForms k 2} (f : Frame r)
    (U : Seven k →ₗ[k] globalSectionsOverField k s H) (inj : Function.Injective U)
    (π : Seven k →ₗ[k] k) (hz : π f.z = 0) (nz : cubic (π ∘ f.y) ≠ 0)
    (x : X) (live : ∀ L, x ∈ nonvanishingLocus H (U L) ↔ π L ≠ 0) :
    ∃ (D : Type u) (_ : CommRing D) (_ : IsDomain D) (_ : Algebra k D)
      (A : globalSectionsOverField k s H →ₗ[k] D)
      (B : globalSectionsOverField k s (H ⊗ H) →ₗ[k] D),
      PrimeReading (productMap s H) (U f.z) A B ∧ cubic (fun t => A (U (f.y t))) ≠ 0 := by
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  let a := U f.z
  let p := Stacks.SheafOfModules.sectionsOfTop H a
  have val : p.eval (op ⊤) = a := Stacks.SheafOfModules.sectionsOfTop_eval_top H a
  have na : a ≠ 0 := (map_ne_zero_iff U inj).mpr f.nz
  have np := val.trans_ne na
  let D := zeroScheme X H (p.eval (op ⊤))
  let i := D.subschemeι
  letI : IsIntegral D.subscheme := primitiveAmpleMember_isIntegral s dim H ample gen p np
  letI : IsLocallyNoetherian D.subscheme := LocallyOfFiniteType.isLocallyNoetherian D.subschemeι
  let L := (Scheme.Modules.pullback i).obj H
  letI : Stacks.Ample.IsInvertibleModule D.subscheme L := isInvertible_pullbackObj i H
  let q := i ≫ s
  let R := recognitionRestriction s H i
  have ker : LinearMap.ker R = Submodule.span k {a} := by
    rw [← show (show globalSectionsOverField k s H from p.eval (op ⊤)) = a from val]
    exact (anticanonicalMemberKernel s dim H anti ample p np).2
  have mem : x ∈ (D.support : Set X) := by
    by_contra h
    have h' := (mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme H (p.eval (op ⊤)) x).mpr h
    rw [val] at h'
    exact (live f.z).mp h' hz
  obtain ⟨y,hy⟩ : x ∈ Set.range i :=
    (Set.ext_iff.mp D.range_subschemeι x).mpr mem
  have live' (w) : i y ∈ nonvanishingLocus H (U w) ↔ π w ≠ 0 := by
    rw [hy]
    exact live w
  obtain ⟨C,cr,dom,alg,V,W,iv,iw,pair,reg⟩ := values_on_member s i j ci H pol f U π nz y live'
  let cmp := Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso i H H
  let S := (globalSectionsOverFieldMap k q cmp.hom).hom.comp (recognitionRestriction s (H ⊗ H) i)
  have mul (x y) : S (productMap s H x y) = productMap q L (R x) (R y) := by
    rw [productMap_apply,productMap_apply]
    exact PanelB.polarizationProduct_pullbackSectionTop i H x y
  refine ⟨C,cr,dom,alg,V.comp R,W.comp S,⟨?_,?_,?_⟩,reg⟩
  · exact (LinearMap.ker_comp_of_ker_eq_bot R (LinearMap.ker_eq_bot.mpr iv)).trans ker
  · intro x y
    change W (S (productMap s H x y)) = V (R x) * V (R y)
    rw [mul,pair]
  intro w hw
  have hz : S w = 0 := iw (hw.trans (map_zero W).symm)
  have raw : pullbackSectionTop i (H ⊗ H) w = 0 := by
    apply Scheme.Modules.hom_app_injective cmp (op ⊤)
    exact hz.trans ((cmp.hom.val.app (op ⊤)).hom.map_zero).symm
  obtain ⟨_, seq⟩ := shortExact_zeroScheme_twist_of_isRegularSection X H p
    (isRegularSection_of_eval_top_ne_zero H p np) H
  have unit : ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app (H ⊗ H)).app ⊤ w = 0 := raw
  obtain ⟨z, hz'⟩ := Stacks.Algebraization.exists_app_eq_of_shortExact _ seq ⊤ w unit
  refine ⟨z, ?_⟩
  rw [productMap_apply]
  exact (congrArg (PanelB.polarizationProduct H z) val.symm).trans
    ((PanelB.polarizationProduct_section_arrow H p z).symm.trans hz')

end FanoThreefolds.PanelE.GenusNineRecognition
