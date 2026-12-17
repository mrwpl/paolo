import FanoThreefolds.NativeGenusBoundNormalDerivative
import FanoThreefolds.NativeGenusBoundBundlePencil
import FanoThreefolds.RecognitionPairKernel
import StacksFrontier.AlgebraicGeometry.ClosedImmersionTFAE.Basic
import StacksFrontier.AlgebraicGeometry.Conormal.QuotientFactorization
import StacksFrontier.AlgebraicGeometry.ConormalComparison.IdealSheafComparison
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.SumSequence
import StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionFullyFaithful.Basic
import StacksFrontier.AlgebraicGeometry.ModuleLimits.Invertible
import StacksFrontier.AlgebraicGeometry.Modules.TensorInvertible

/-! Normal derivatives of sections vanishing on a closed subscheme.
Use a linear lift through the ideal sequence and then restrict the
lift. The sections of the resulting bundle are tested by a pencil. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open Stacks.ProjectiveFromSections (resT)

universe u v
namespace FanoThreefolds.PanelE.GenusBound.Ratio
noncomputable section

attribute [local instance] recognitionDivisorInvertible
@[instance_reducible] noncomputable local instance normalLiftTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X C S : Scheme.{u}} (s : X ⟶ Spec (.of k))

theorem restriction_value (M : X.Modules) (i : C ⟶ X) (w : globalSectionsOverField k s M) :
    recognitionRestriction s M i w = pullbackGlobalSections i M w :=
  (pullbackGlobalSections_eq_pullbackSectionTop i M w).symm

private theorem iso_vanishing {M N : X.Modules} (e : M ≅ N) (i : C ⟶ X)
    (w : Γ(M,⊤)) :
    pullbackGlobalSections i N (e.hom.app ⊤ w) = 0 ↔ pullbackGlobalSections i M w = 0 := by
  let g := (Scheme.Modules.pullback i).map e.hom
  letI : Mono g := inferInstanceAs (Mono ((Scheme.Modules.pullback i).mapIso e).hom)
  have inj := Stacks.AlgebraicGeometry.Modules.injective_app_of_mono g ⊤
  rw [pullbackGlobalSections_natural i e.hom w]
  exact ⟨fun h => inj (h.trans (map_zero (g.app ⊤).hom).symm),
    fun h => (congrArg (fun x => g.app ⊤ x) h).trans (map_zero (g.app ⊤).hom)⟩

private theorem lift_linear {A M : X.Modules} (i : C ⟶ X) (f : A ⟶ M)
    (h : f ≫ (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M = 0)
    (seq : (ShortComplex.mk f _ h).ShortExact)
    {W : Type v} [AddCommGroup W] [Module k W]
    (T : W →ₗ[k] globalSectionsOverField k s M)
    (van : ∀ w, pullbackGlobalSections i M (T w) = 0) :
    ∃ g : W →ₗ[k] globalSectionsOverField k s A, ∀ w, f.app ⊤ (g w) = T w := by
  let α := (globalSectionsOverFieldMap k s f).hom
  let β := (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M
  letI : Mono f := seq.mono_f
  have mem (w : W) : T w ∈ LinearMap.range α := by
    have v := van w
    rw [pullbackGlobalSections_eq_unit] at v
    obtain ⟨t,ht⟩ := Stacks.AlgebraicGeometry.Modules.exists_app_eq_of_exact
      f β h seq.exact ⊤ (T w) v
    exact ⟨t,ht⟩
  let R := T.codRestrict (LinearMap.range α) mem
  obtain ⟨q,hq⟩ := α.rangeRestrict.exists_rightInverse_of_surjective α.range_rangeRestrict
  refine ⟨q.comp R,fun w => ?_⟩
  have exactR : α.rangeRestrict (q (R w)) = R w := LinearMap.ext_iff.mp hq _
  exact congrArg Subtype.val exactR

abbrev twistedConormal (i : C ⟶ X) [IsImmersion i] (M : X.Modules) : C.Modules :=
  (show C.Modules from Stacks.Conormal.conormalSheaf i) ⊗ (Scheme.Modules.pullback i).obj M

private abbrev idealMod (D : X.IdealSheafData) : X.Modules :=
  Stacks.Divisors.idealSheafOfModules D

private def restrictionTwist (D : X.IdealSheafData) (M : X.Modules) :
    (Scheme.Modules.pullback D.subschemeι).obj (idealMod D ⊗ M) ≅
      twistedConormal D.subschemeι M :=
  let i := D.subschemeι
  let c : (Scheme.Modules.pullback i).obj (idealMod D) ≅
      (show D.subscheme.Modules from Stacks.Conormal.conormalSheaf i) :=
    Stacks.Immersion.conormalSheafSelfIso i
  Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso i (idealMod D) M ≪≫
    whiskerRightIso c ((Scheme.Modules.pullback i).obj M)

private theorem twist_sequence (D : X.IdealSheafData) (M : X.Modules)
    [Stacks.Ample.IsInvertibleModule X M] :
    let r := (Scheme.Modules.pullbackPushforwardAdjunction D.subschemeι).unit.app M
    ∃ (f : idealMod D ⊗ M ⟶ M) (h : f ≫ r = 0), (ShortComplex.mk f r h).ShortExact := by
  intro r
  obtain ⟨h,seq⟩ := Stacks.Divisors.exists_shortExact_invertibleTwist D M
    (recognitionDivisorInvertible X M)
  exact ⟨_,h,seq⟩

/-- The derivative on any linear family whose sections vanish
on the closed subscheme. Its vanishing at a marked point forces
a zero first jet of the original section in every affine frame. -/
theorem normal_lift (D : X.IdealSheafData) (M : X.Modules)
    [Stacks.Ample.IsInvertibleModule X M]
    {W : Type v} [AddCommGroup W] [Module k W]
    (T : W →ₗ[k] globalSectionsOverField k s M)
    (van : ∀ w, pullbackGlobalSections D.subschemeι M (T w) = 0) :
    let i := D.subschemeι
    let E := twistedConormal i M
    ∃ δ : W →ₗ[k] globalSectionsOverField k (i ≫ s) E,
      ∀ {S : Scheme.{u}} (p : S ⟶ D.subscheme) [IsAffine S]
        {U : X.Opens} (_ : IsAffineOpen U) (inside : ⊤ ≤ (p ≫ i) ⁻¹ᵁ U),
        Function.Surjective ((p ≫ i).appLE U ⊤ inside).hom →
        ∀ (e : Γ(M,U) ≃ₗ[Γ(X,U)] Γ(X,U)) (w : W), pullbackGlobalSections p E (δ w) = 0 →
          e (resT U (T w)) ∈ RingHom.ker ((p ≫ i).appLE U ⊤ inside).hom ^ 2 := by
  intro i E
  let A : X.Modules := idealMod D ⊗ M
  letI : M.IsQuasicoherent := isQuasicoherent_of_isInvertible M
  letI : A.IsQuasicoherent := Scheme.Modules.isQuasicoherent_tensorObj (idealMod D) M
    (Stacks.AlgebraicGeometry.ClosedImmersionTFAE.isQuasicoherent_idealSheaf D.subschemeι)
    inferInstance
  obtain ⟨f,h,seq⟩ := twist_sequence D M
  obtain ⟨g,hg⟩ := lift_linear s i f h seq T van
  let b : (Scheme.Modules.pullback i).obj A ≅ E := restrictionTwist D M
  let a := (recognitionRestriction s A i).comp g
  let δ := (globalSectionsOverFieldMap k (i ≫ s) b.hom).hom.comp a
  refine ⟨δ,?_⟩
  intro S p aff U hU inside sur e w zero
  have v := (iso_vanishing b p (a w)).mp zero
  have value : pullbackGlobalSections i A (g w) = a w := (restriction_value s A i (g w)).symm
  have vz := (congrArg (fun t => pullbackGlobalSections p ((Scheme.Modules.pullback i).obj A) t)
    value).trans v
  have q := normalDerivative_zero i p f h hU inside sur e (g w) vz
  rw [hg w] at q
  exact q

variable {F Q E : X.Modules}

/-- Multiplication by a section of Q, using the specified twist
comparison to place the result in the bundle E. -/
def bundlePencil (e : F ⊗ Q ≅ E) :
    globalSectionsOverField k s Q →ₗ[k] globalSectionsOverField k s F →ₗ[k]
      globalSectionsOverField k s E :=
  ((globalSectionsOverFieldMap k s e.hom).hom.compRight k).comp (sectionPencil s F Q)

/-- For a nonzero section, division is equivalent to restriction
being zero. No choice of a point on the curve is needed here. -/
theorem bundlePencil_exact [IsIntegral X] [Stacks.Ample.IsInvertibleModule X Q]
    {n : ℕ} [SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} F n]
    (e : F ⊗ Q ≅ E) (a : globalSectionsOverField k s Q) (ne : a ≠ 0) :
    let p := (zeroScheme X Q a).subschemeι
    Function.Injective (bundlePencil s e a) ∧
      ∀ v, v ∈ LinearMap.range (bundlePencil s e a) ↔ pullbackGlobalSections p E v = 0 := by
  intro p
  obtain ⟨inj,ker⟩ := sectionPencil_exact s F Q (n:=n) a ne
  have hom := Stacks.AlgebraicGeometry.Modules.injective_app_of_mono e.hom ⊤
  refine ⟨fun _ _ h => inj (hom h),fun v => ⟨?_,?_⟩⟩
  · rintro ⟨u,rfl⟩
    exact (iso_vanishing e p (sectionPencil s F Q a u)).mpr
      ((ker _).mp ⟨u,rfl⟩)
  · intro hv
    let w : globalSectionsOverField k s (F ⊗ Q) := e.inv.app ⊤ v
    have hw : pullbackGlobalSections p (F ⊗ Q) w = 0 := (iso_vanishing e.symm p v).mpr hv
    obtain ⟨u,hu⟩ := (ker _).mpr hw
    refine ⟨u,?_⟩
    exact (congrArg (fun t => e.hom.app ⊤ t) hu).trans
      (congrArg (fun f : E ⟶ E => f.app ⊤ v) e.inv_hom_id)

end
end FanoThreefolds.PanelE.GenusBound.Ratio
