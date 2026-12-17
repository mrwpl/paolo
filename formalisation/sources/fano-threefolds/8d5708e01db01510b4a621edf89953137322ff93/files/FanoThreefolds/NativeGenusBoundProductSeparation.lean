import FanoThreefolds.NativeGenusBoundPlaneTests
import FanoThreefolds.PanelECanonicalSeparation
import FanoThreefolds.PanelEProjectedBertini
import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.SplitQuotientComplementNonvanishing
import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpaceHyperplaneSection
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeExactSequenceTwist

/-! Two jointly monomorphic projective coordinates separate every
degree-two subscheme by the exterior product of the two twists.
This includes a conic times a projective line with its scroll embedding. -/

open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open MMP.Threefold.Bridges (twistOne formSection mem_nonvanishingOpen_formSection_iff)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Conic

attribute [local instance] recognitionDivisorInvertible MvPolynomial.gradedAlgebra
@[instance_reducible] noncomputable local instance scrollTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property
@[instance_reducible] noncomputable local instance scrollSymmetry (X : Scheme.{u}) :
    SymmetricCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorSymmetric X.sheaf.obj X.ringCatSheaf.property
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X Z Y : Scheme.{u}} {n m : ℕ}

set_option maxHeartbeats 500000 in
private theorem pullback_tensor_iso (h : Z ⟶ X) (M : X.Modules)
    {A B : X.Modules} (g : A ⟶ B) (hg : IsIso ((Scheme.Modules.pullback h).map g)) :
    IsIso ((Scheme.Modules.pullback h).map (M ◁ g)) := by
  have hwhisker : ((Functor.uncurry.obj (Stacks.SheafOfModules.Tensor.sheafTensor
        ⟨((X.toRingedSpace)).presheaf, ((X.toRingedSpace)).IsSheaf⟩))).map
        (((𝟙 M, g)) : ((M, A) : X.Modules × X.Modules) ⟶ ((M, B) : X.Modules × X.Modules)) =
      M ◁ g :=
    Stacks.SheafOfModules.Tensor.sheafTensor_uncurry_map _ (𝟙 M) g
  have hnat : (Scheme.Modules.pullback h).map (M ◁ g) ≫
        (Stacks.RingedSpace.comparisonNatTrans h.toLRSHom.toShHom).app
          ((M, B) : X.Modules × X.Modules) =
      (Stacks.RingedSpace.comparisonNatTrans h.toLRSHom.toShHom).app
          ((M, A) : X.Modules × X.Modules) ≫
        ((Functor.uncurry.obj (Stacks.SheafOfModules.Tensor.sheafTensor
          ⟨Z.toRingedSpace.presheaf, Z.toRingedSpace.IsSheaf⟩))).map
          (((Scheme.Modules.pullback h).map (𝟙 M), (Scheme.Modules.pullback h).map g) :
            ((Scheme.Modules.pullback h).obj M, (Scheme.Modules.pullback h).obj A) ⟶
              ((Scheme.Modules.pullback h).obj M, (Scheme.Modules.pullback h).obj B)) := by
    rw [← hwhisker]
    exact (Stacks.RingedSpace.comparisonNatTrans h.toLRSHom.toShHom).naturality
      (X := ((M, A) : X.Modules × X.Modules)) (Y := ((M, B) : X.Modules × X.Modules)) (𝟙 M, g)
  letI i₁ : IsIso ((Stacks.RingedSpace.comparisonNatTrans h.toLRSHom.toShHom).app
      ((M, A) : X.Modules × X.Modules)) :=
    Stacks.RingedSpace.comparisonNatTrans_app_isIso h.toLRSHom.toShHom _
  letI i₂ : IsIso ((Stacks.RingedSpace.comparisonNatTrans h.toLRSHom.toShHom).app
      ((M, B) : X.Modules × X.Modules)) :=
    Stacks.RingedSpace.comparisonNatTrans_app_isIso h.toLRSHom.toShHom _
  let p : ((Scheme.Modules.pullback h).obj M, (Scheme.Modules.pullback h).obj A) ⟶
      ((Scheme.Modules.pullback h).obj M, (Scheme.Modules.pullback h).obj B) :=
    ((Scheme.Modules.pullback h).map (𝟙 M), (Scheme.Modules.pullback h).map g)
  letI : IsIso p := (isIso_prod_iff (C := Z.Modules) (D := Z.Modules) (f := p)).mpr
    ⟨inferInstanceAs (IsIso ((Scheme.Modules.pullback h).map (𝟙 M))),hg⟩
  letI : IsIso ((Functor.uncurry.obj (Stacks.SheafOfModules.Tensor.sheafTensor
      ⟨Z.toRingedSpace.presheaf, Z.toRingedSpace.IsSheaf⟩)).map p) := by infer_instance
  exact IsIso.of_isIso_fac_right hnat

private theorem onto_of_iso_on_test (h : Z ⟶ X) {L N : X.Modules} (u : L ⟶ N)
    (iso : IsIso ((Scheme.Modules.pullback h).map u))
    (sur : Function.Surjective (pullbackSectionTop h L)) :
    Function.Surjective (pullbackSectionTop h N) := by
  letI := iso
  let e := asIso ((Scheme.Modules.pullback h).map u)
  intro y
  obtain ⟨x,hx⟩ := sur (e.inv.app ⊤ y)
  refine ⟨u.app ⊤ x,?_⟩
  exact (pullbackSectionTop_naturality h u x).symm.trans
    ((congrArg (e.hom.app ⊤) hx).trans (Scheme.Modules.app_inv_app e.symm ⊤ y))

/-- Multiply sections of the first factor by one linear form of the
second factor avoiding the whole finite test. -/
private theorem onto_tensor [Infinite k] [Finite Z] (h : Z ⟶ X) (M : X.Modules)
    (r : X ⟶ AlgebraicGeometry.Proj (polyGrading k m))
    (sur : Function.Surjective (pullbackSectionTop h M)) :
    Function.Surjective (pullbackSectionTop h
      (M ⊗ (Scheme.Modules.pullback r).obj (twistOne k m))) := by
  let L := twistOne k m
  let N := (Scheme.Modules.pullback r).obj L
  letI : Stacks.Ample.IsInvertibleModule X N := isInvertible_pullbackObj r L
  obtain ⟨F,hF,_,avoid⟩ :=
    Stacks.AlgebraicGeometry.ProjectiveSpaceHyperplaneSection.exists_mem_polyGradingOne_notMem
      k m (fun z : Z => r (h z))
  let t := formSection (k := k) (K := m) ⟨F,hF⟩
  let x := pullbackSectionHom r L ⊤ ⊤ r.preimage_top.ge t
  have nv : Set.range h.base ⊆ Stacks.Ample.nonvanishingLocus N x := by
    rintro _ ⟨z,rfl⟩
    apply (Scheme.Modules.mem_nonvanishingLocus_pullbackSectionHom_top_iff r L t (h z)).mpr
    exact (mem_nonvanishingOpen_formSection_iff (K := m) ⟨F,hF⟩ (r (h z))).mpr (avoid z)
  let u := Scheme.Modules.unitHomEquivTop N x
  have hu : IsIso ((Scheme.Modules.pullback h).map u) :=
    Scheme.Modules.isIso_pullback_map_unitHomEquivTop_of_range_subset N x h nv
  refine onto_of_iso_on_test h ((ρ_ M).inv ≫ (M ◁ u)) ?_ sur
  rw [Functor.map_comp]
  letI := pullback_tensor_iso h M u hu
  infer_instance

private theorem mono_rank (p : Z ⟶ Spec (.of k)) [IsClosedImmersion p] :
    letI : Algebra k Γ(Z, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop).hom.toAlgebra
    Module.finrank k Γ(Z, ⊤) ≤ 1 := by
  letI : Algebra k Γ(Z, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop).hom.toAlgebra
  have onto : Function.Surjective (Algebra.linearMap k Γ(Z, ⊤)) := by
    have app : Function.Surjective p.appTop := p.app_surjective ⊤ (isAffineOpen_top _)
    exact app.comp (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv).2
  exact (LinearMap.finrank_le_finrank_of_surjective onto).trans (Module.finrank_self k).le


private theorem constant_factor [Nonempty Z] (q : X ⟶ Spec (.of k)) [IsProper q]
    (a : Z ⟶ X) [IsClosedImmersion a] (len : IsZeroDimensionalOfDegree (a ≫ q) 2)
    (p : X ⟶ AlgebraicGeometry.Proj (polyGrading k n)) (tr : p ≫ projToSpecCoeff k n = q)
    (fails : ¬ Function.Surjective (pullbackSectionTop a ((Scheme.Modules.pullback p).obj
      (twistOne k n)))) :
    ∃ w : Spec (.of k) ⟶ AlgebraicGeometry.Proj (polyGrading k n), a ≫ p = (a ≫ q) ≫ w := by
  have tri : (a ≫ p) ≫ projToSpecCoeff k n = a ≫ q := by rw [Category.assoc,tr]
  letI : IsProper ((a ≫ p) ≫ projToSpecCoeff k n) := by rw [tri]; infer_instance
  have len' : IsZeroDimensionalOfDegree ((a ≫ p) ≫ projToSpecCoeff k n) 2 := by rw [tri]; exact len
  have fail : ¬ Function.Surjective (pullbackSectionTop (a ≫ p) (twistOne k n)) :=
    fun h => fails (surjective_sectionPullback_toImage_of_comp a p (twistOne k n) h)
  obtain ⟨w,_,e⟩ := projectiveTest_constant_of_nonseparation (a ≫ p) len' fail
  rw [tri] at e
  exact ⟨w,e.symm⟩

private theorem impossible_mono (t : Z ⟶ Spec (.of k)) [IsProper t]
    (len : IsZeroDimensionalOfDegree t 2) (mono : Mono t) : False := by
  letI : IsClosedImmersion t := (IsClosedImmersion.iff_isProper_and_mono t).2 ⟨inferInstance,mono⟩
  letI : Algebra k Γ(Z, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ t.appTop).hom.toAlgebra
  have two : Module.finrank k Γ(Z, ⊤) = 2 := len.2
  exact (by decide : ¬ (2 : ℕ) ≤ 1) (two.ge.trans (mono_rank t))

variable [IsAlgClosed k]

set_option maxHeartbeats 500000 in
theorem product_test (q : X ⟶ Spec (.of k)) [IsProper q]
    (p : X ⟶ AlgebraicGeometry.Proj (polyGrading k n)) (tp : p ≫ projToSpecCoeff k n = q)
    (r : X ⟶ AlgebraicGeometry.Proj (polyGrading k m)) (tr : r ≫ projToSpecCoeff k m = q)
    (joint : ∀ {U : Scheme.{u}} (f g : U ⟶ X), f ≫ p = g ≫ p → f ≫ r = g ≫ r → f = g)
    (a : Z ⟶ X) [IsClosedImmersion a] (len : IsZeroDimensionalOfDegree (a ≫ q) 2) :
    Function.Surjective (pullbackSectionTop a
      ((Scheme.Modules.pullback p).obj (twistOne k n) ⊗ (Scheme.Modules.pullback r).obj (twistOne k m))) := by
  classical
  let t := a ≫ q
  letI : IsProper t := inferInstanceAs (IsProper (a ≫ q))
  letI : IsFinite t := isFinite_of_isProper_of_topologicalKrullDim_le_zero t len.1
  letI : Finite Z := finite_of_isFinite_over_field k t
  letI : Nonempty Z := by
    by_contra empty
    letI : IsEmpty Z := not_nonempty_iff.mp empty
    letI : Algebra k Γ(Z,⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ t.appTop).hom.toAlgebra
    have eq := finrank_globalSections_eq_finsum_finrank_stalk k t
    have two : Module.finrank k Γ(Z,⊤) = 2 := len.2
    simp only [finsum_of_isEmpty] at eq
    omega
  let M := (Scheme.Modules.pullback p).obj (twistOne k n)
  let N := (Scheme.Modules.pullback r).obj (twistOne k m)
  by_contra fail
  have fm : ¬ Function.Surjective (pullbackSectionTop a M) :=
    fun s => fail (onto_tensor a M r s)
  have fn : ¬ Function.Surjective (pullbackSectionTop a N) := fun s =>
    fail (PanelB.degreeFiveRestrictionSurjectiveOfIso a (β_ N M) (onto_tensor a N p s))
  obtain ⟨u,hu⟩ := constant_factor q a len p tp fm
  obtain ⟨v,hv⟩ := constant_factor q a len r tr fn
  apply impossible_mono t len
  constructor
  intro U f g eq
  apply (cancel_mono a).mp
  apply joint
  · rw [Category.assoc f a p,Category.assoc g a p,hu,← Category.assoc f (a ≫ q) u,
      ← Category.assoc g (a ≫ q) u]
    exact congrArg (· ≫ u) eq
  · rw [Category.assoc f a r,Category.assoc g a r,hv,← Category.assoc f (a ≫ q) v,
      ← Category.assoc g (a ≫ q) v]
    exact congrArg (· ≫ v) eq

variable {T : Scheme.{u}}

private theorem compose_sections (i : T ⟶ X) (j : X ⟶ Y) (H : Y.Modules)
    (full : Function.Surjective (pullbackSectionTop j H))
    (onto : Function.Surjective (pullbackSectionTop i ((Scheme.Modules.pullback j).obj H))) :
    Function.Surjective (pullbackSectionTop (i ≫ j) H) := by
  let e := (Scheme.Modules.pullbackComp i j).app H
  intro y
  obtain ⟨a,ha⟩ := onto (e.inv.app ⊤ y)
  obtain ⟨b,hb⟩ := full a
  exact ⟨b,Scheme.Modules.inv_app_injective e (op ⊤)
    ((pullbackSectionTop_comp i j H b).trans ((congrArg (pullbackSectionTop i _) hb).trans ha))⟩

/-- Any complete system whose restriction is this product polarization
embeds the product surface. -/
theorem product_immersion (q : Y ⟶ Spec (.of k)) [IsProper q]
    (i : X ⟶ Y) [IsClosedImmersion i] (A : Y.Modules) [Stacks.Ample.IsInvertibleModule Y A]
    (p : X ⟶ AlgebraicGeometry.Proj (polyGrading k n)) (tp : p ≫ projToSpecCoeff k n = i ≫ q)
    (r : X ⟶ AlgebraicGeometry.Proj (polyGrading k m)) (tr : r ≫ projToSpecCoeff k m = i ≫ q)
    (joint : ∀ {U : Scheme.{u}} (f g : U ⟶ X), f ≫ p = g ≫ p → f ≫ r = g ≫ r → f = g)
    (tensor : (Scheme.Modules.pullback p).obj (twistOne k n) ⊗
      (Scheme.Modules.pullback r).obj (twistOne k m) ≅ (Scheme.Modules.pullback i).obj A)
    (sur : Function.Surjective (recognitionRestriction q A i))
    (j : Y ⟶ Z) (s : Z ⟶ Spec (.of k)) [IsSeparated s] (tri : j ≫ s = q)
    (L : Z.Modules) [Stacks.Ample.IsInvertibleModule Z L]
    (pol : (Scheme.Modules.pullback j).obj L ≅ A)
    (full : Function.Surjective (pullbackSectionTop j L)) : IsClosedImmersion (i ≫ j) := by
  apply Point.plane_immersion q i A j s tri L pol full
  intro W a cl len
  letI := cl
  refine compose_sections a i A sur ?_
  exact PanelB.degreeFiveRestrictionSurjectiveOfIso a tensor
    (product_test (i ≫ q) p tp r tr joint a len)

end FanoThreefolds.PanelE.GenusBound.Conic
