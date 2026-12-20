import FanoThreefolds.NativeGenusBoundSurfaceImage
import FanoThreefolds.PanelEProjectedSystems
import StacksFrontier.AlgebraicGeometry.Scheme.IdealSheafComapMul
import StacksFrontier.AlgebraicGeometry.WeilCohomology.Correspondences.GraphCodimension

/-! Extension of the integral strict transform across the exceptional
divisor. No smoothness or normality of the original member is needed. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace MonoidalCategory Opposite
open Stacks.Divisors (IsEffectiveCartierDivisor divisorSheaf)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Conic

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X Y S : Scheme.{u}}

private theorem integral_of_generic_open [IsLocallyNoetherian S]
    (s1 : HasPropertySk S 1) (U : S.Opens) (contains : genericPoints S ⊆ (U : Set S))
    [IsIntegral U.toScheme] : IsIntegral S := by
  letI : IsLocallyNoetherian U.toScheme := LocallyOfFiniteType.isLocallyNoetherian U.ι
  have full : closure (U : Set S) = Set.univ := by
    apply Set.eq_univ_of_univ_subset
    rw [← genericPoints.closure (α := S)]
    exact closure_mono contains
  letI : IrreducibleSpace S := (irreducibleSpace_def S).2 (by
    change IsIrreducible (Set.univ : Set S)
    rw [← full]
    apply IsIrreducible.closure
    rw [← Scheme.Opens.range_ι U,← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ U.toScheme).image U.ι U.ι.continuous.continuousOn)
  letI : IsReduced S := (isReduced_iff_hasPropertyS1_and_isRegularInCodimension_zero S).2
    ⟨s1, by
      intro z hz
      have zero : ringKrullDim (S.presheaf.stalk z) = 0 :=
        le_antisymm hz ringKrullDim_nonneg_of_nontrivial
      let x : U.toScheme := ⟨z,contains ((ringKrullDim_stalk_eq_zero_iff_mem_genericPoints S z).1 zero)⟩
      let e := (U.stalkIso x).commRingCatIsoToRingEquiv
      have source : ringKrullDim (S.presheaf.stalk (U.ι x)) ≤ 0 := hz
      have localDim : ringKrullDim (U.toScheme.presheaf.stalk x) ≤ 0 := by
        rw [ringKrullDim_eq_of_ringEquiv e]
        exact source
      letI : IsRegularLocalRing (U.toScheme.presheaf.stalk x) :=
        ((isReduced_iff_hasPropertyS1_and_isRegularInCodimension_zero U.toScheme).1
          (isReduced_of_isIntegral U.toScheme)).2 x localDim
      exact IsRegularLocalRing.of_ringEquiv e⟩
  exact isIntegral_of_irreducibleSpace_of_isReduced _

theorem pure_surface [IsIntegral X] (q : X ⟶ Spec (.of k)) [LocallyOfFiniteType q]
    (dx : topologicalKrullDim X = 3) (D : X.IdealSheafData) [cart : IsEffectiveCartierDivisor D]
    [Nonempty D.subscheme] :
    TopologicalSpace.Equidimensional D.subscheme ∧ topologicalKrullDim D.subscheme = 2 := by
  have rel : RelativeDimension q 3 :=
    (relativeDimension_iff_forall_topologicalKrullDimAt q 3).2 fun x =>
      (topologicalKrullDimAt_eq_fiber_of_subsingleton q x).symm.trans
        ((topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k X q x).symm.trans dx)
  have d := relativeDimension_of_isRelativeEffectiveCartierDivisor q 2 rel D
    ⟨cart,flat_of_isField_stalk _ (fun x => isField_stalk_Spec_field k ((D.subschemeι ≫ q) x))⟩
  exact equidimensional_and_topologicalKrullDim_of_relativeDimension k (D.subschemeι ≫ q) 2 d

private theorem generic_dimension {Z : Type u} [TopologicalSpace Z]
    (pureZ : TopologicalSpace.Equidimensional Z) (x : Z) (hx : x ∈ genericPoints Z) :
    topologicalKrullDim (closure ({x} : Set Z)) = topologicalKrullDim Z := by
  have member : closure ({x} : Set Z) ∈ irreducibleComponents Z := hx
  rw [AlgebraicGeometry.topologicalKrullDim_eq_iSup_irreducibleComponents Z]
  exact le_antisymm (le_iSup₂_of_le _ member le_rfl)
    (iSup₂_le fun W hW => (pureZ W hW _ member).le)

private theorem generic_outside (D E : X.IdealSheafData) [IsIntegral E.subscheme]
    (pureD : TopologicalSpace.Equidimensional D.subscheme) (dD : topologicalKrullDim D.subscheme = 2)
    (dE : topologicalKrullDim E.subscheme = 2) (away : ¬ (E.support : Set X) ⊆ D.support)
    (x : D.subscheme) (hx : x ∈ genericPoints D.subscheme) : D.subschemeι x ∉ E.support := by
  let i := D.subschemeι
  have im : i '' closure ({x} : Set D.subscheme) = closure ({i x} : Set X) := by
    simpa only [Set.image_singleton] using
      (i.isClosedMap.closure_image_eq_of_continuous i.continuous ({x} : Set D.subscheme)).symm
  let e := (i.isEmbedding.homeomorphImage (closure ({x} : Set D.subscheme))).trans (Homeomorph.setCongr im)
  have loc := generic_dimension pureD x hx
  let B := Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({i x} : Set X))
  have coe : (B.support : Set X) = closure ({i x} : Set X) :=
    Scheme.IdealSheafData.coe_support_vanishingIdeal _
  have db : topologicalKrullDim B.subscheme = 2 := by
    change topologicalKrullDim (B.support : Set X) = 2
    rw [coe]
    exact (IsHomeomorph.topologicalKrullDim_eq _ e.isHomeomorph).symm.trans (loc.trans dD)
  intro inside
  have inc : (B.support : Set X) ⊆ E.support := by
    rw [coe]
    exact closure_minimal (Set.singleton_subset_iff.mpr inside) E.support.isClosed
  have eq := Point.surface_support_eq B E db dE.le inc
  apply away
  rw [← eq,coe]
  exact closure_minimal (Set.singleton_subset_iff.mpr x.2) D.support.isClosed

private theorem open_cut (r : S ⟶ X) [IsOpenImmersion r]
    (D : X.IdealSheafData) (J : S.IdealSheafData) (eq : D.comap r = J) :
    ∃ j : J.subscheme ⟶ D.subscheme, IsOpenImmersion j ∧
      Set.range j = D.subschemeι ⁻¹' Set.range r := by
  subst J
  let e := D.comapIso r
  exact ⟨e.hom ≫ pullback.snd r D.subschemeι,inferInstance,
    (e.hom.surjective.range_comp (pullback.snd r D.subschemeι)).trans
      (Scheme.Pullback.range_snd r D.subschemeι)⟩

private theorem integral_away (D E : X.IdealSheafData) (v : X.Opens) (rv : (v : Set X) = (E.support : Set X)ᶜ)
    (g : v.toScheme ⟶ Y) [IsOpenImmersion g] (J : Y.IdealSheafData) [IsIntegral J.subscheme]
    (total : J.comap g = D.comap v.ι) (hit : ∃ z : J.subscheme, J.subschemeι z ∈ Set.range g) :
    ∃ U : D.subscheme.Opens, IsIntegral U.toScheme ∧
      ∀ x : D.subscheme, D.subschemeι x ∉ E.support → x ∈ U := by
  let F := D.comap v.ι
  obtain ⟨j,hj,rj⟩ := open_cut g J F total
  letI := hj
  obtain ⟨z,hz⟩ := hit
  have mem : z ∈ Set.range j := by rw [rj]; exact hz
  letI : Nonempty F.subscheme := ⟨mem.choose⟩
  letI : IsIntegral F.subscheme := isIntegral_of_isOpenImmersion j
  obtain ⟨a,ha,ra⟩ := open_cut v.ι D F rfl
  letI := ha
  refine ⟨a.opensRange,IsIntegral.of_isIso a.isoOpensRange.hom,?_⟩
  intro x hx
  change x ∈ Set.range a
  rw [ra,Scheme.Opens.range_ι,rv]
  exact hx

private theorem avoiding_integral [IsIntegral X] (q : X ⟶ Spec (.of k)) [Smooth q]
    (dx : topologicalKrullDim X = 3) (D : X.IdealSheafData) [cart : IsEffectiveCartierDivisor D]
    (E : X.IdealSheafData) [IsIntegral E.subscheme] (dE : topologicalKrullDim E.subscheme = 2)
    (away : ¬ (E.support : Set X) ⊆ D.support) (U : D.subscheme.Opens) [IsIntegral U.toScheme]
    (hu : ∀ x : D.subscheme, D.subschemeι x ∉ E.support → x ∈ U) :
    IsIntegral D.subscheme ∧ topologicalKrullDim D.subscheme = 2 := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian q
  letI : IsLocallyNoetherian D.subscheme := LocallyOfFiniteType.isLocallyNoetherian D.subschemeι
  letI : Nonempty D.subscheme := ⟨U.ι (Classical.arbitrary U.toScheme)⟩
  obtain ⟨pureD,dD⟩ := pure_surface q dx D
  have cm := cartierCutCohenMacaulay D cart (isCohenMacaulay_of_isRegular (isRegular_of_smooth_over_field q))
  have s1 := (isCohenMacaulay_iff_forall_hasPropertySk D.subscheme).1 cm 1
  exact ⟨integral_of_generic_open s1 U (fun x hx => hu x (generic_outside D E pureD dD dE away x hx)),dD⟩

set_option maxHeartbeats 550000 in
/-- A Cartier divisor obtained by removing the full exceptional
factor of the inverse image of a prime surface is an integral surface. -/
theorem strict_integral (I : Y.IdealSheafData) (di : topologicalKrullDim I.subscheme ≤ 1)
    [IsIntegral (blowUp I)] (q : blowUp I ⟶ Spec (.of k)) [Smooth q]
    (dx : topologicalKrullDim (blowUp I) = 3)
    [IsIntegral (exceptionalIdeal I).subscheme]
    (de : topologicalKrullDim (exceptionalIdeal I).subscheme = 2)
    (J : Y.IdealSheafData) [IsIntegral J.subscheme] (dj : topologicalKrullDim J.subscheme = 2)
    (D : (blowUp I).IdealSheafData) [IsEffectiveCartierDivisor D]
    (away : ¬ ((exceptionalIdeal I).support : Set (blowUp I)) ⊆ D.support)
    (r : ℕ) (eq : J.comap (blowUpToBase I) = (exceptionalIdeal I)^r * D) :
    IsIntegral D.subscheme ∧ topologicalKrullDim D.subscheme = 2 := by
  let f := blowUpToBase I
  let E := exceptionalIdeal I
  let U : Y.Opens := ⟨I.supportᶜ,I.support.isClosed.isOpen_compl⟩
  let V := f ⁻¹ᵁ U
  let g := V.ι ≫ f
  letI : IsIso (f ∣_ U) := isIso_blowUp_restrict_compl_support I
  have face : (f ∣_ U) ≫ U.ι = g := morphismRestrict_ι f U
  letI : IsOpenImmersion g := by rw [← face]; infer_instance
  have hit : ∃ z : J.subscheme, J.subschemeι z ∈ Set.range g := by
    have outside : ¬ (J.support : Set Y) ⊆ I.support := by
      intro sub
      have bound : topologicalKrullDim J.subscheme ≤ 1 := (Stacks.AlgebraicGeometry.ComponentDegrees.topologicalKrullDim_le_of_subset sub).trans di
      rw [dj] at bound
      exact (by decide : ¬ (2 : WithBot ℕ∞) ≤ 1) bound
    obtain ⟨y,hy,hout⟩ := Set.not_subset.mp outside
    refine ⟨⟨y,hy⟩,?_⟩
    let z : U.toScheme := ⟨y,hout⟩
    let e := asIso (f ∣_ U)
    rw [← face]
    exact ⟨e.inv z,congrArg (fun w : U.toScheme => U.ι w) (Scheme.inv_hom_apply e z)⟩
  have rv : (V : Set (blowUp I)) = (E.support : Set (blowUp I))ᶜ := by
    unfold E
    change _ = ((I.comap f).support : Set (blowUp I))ᶜ
    rw [Scheme.IdealSheafData.support_comap] <;> rfl
  have trivial : E.comap V.ι = 1 := by
    rw [Scheme.IdealSheafData.one_eq_top]
    apply (Scheme.IdealSheafData.support_eq_bot_iff _).mp
    rw [Scheme.IdealSheafData.support_comap]
    apply Closeds.ext
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x
    have hx : V.ι x ∈ (V : Set (blowUp I)) := x.2
    rw [rv] at hx
    exact hx
  have total : J.comap g = D.comap V.ι := by
    change J.comap (V.ι ≫ blowUpToBase I) = _
    rw [Scheme.IdealSheafData.comap_comp,eq,Stacks.IdealSheaf.comap_mul,Stacks.IdealSheaf.comap_pow]
    change (E.comap V.ι)^r * _ = _
    rw [trivial,one_pow,one_mul]
  obtain ⟨W,sw,hw⟩ := integral_away D E V rv g J total hit
  letI := sw
  exact avoiding_integral q dx D E de away W hw

open LowGenus
attribute [local instance] recognitionDivisorInvertible
@[instance_reducible] noncomputable local instance strictTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

private theorem descend_section [IsIntegral X] (s : Y ⟶ Spec (.of k))
    (f : X ⟶ Y) [IsIso f.c] (H : Y.Modules) [Stacks.Ample.IsInvertibleModule Y H]
    (M : X.Modules) [Stacks.Ample.IsInvertibleModule X M]
    (P : X.IdealSheafData) [IsEffectiveCartierDivisor P]
    (e : M ⊗ divisorSheaf P ≅ (Scheme.Modules.pullback f).obj H) (t : Γ(M,⊤)) (nt : t ≠ 0) :
    ∃ a : Γ(H,⊤), a ≠ 0 ∧ (zeroScheme Y H a).comap f = P * zeroScheme X M t := by
  let G := (Scheme.Modules.pullback f).obj H
  letI : Stacks.Ample.IsInvertibleModule X G := isInvertible_pullbackObj f H
  let μ := (globalSectionsOverFieldMap k (f ≫ s) (fixedResidualMultiply M P ≫ e.hom)).hom
  have inj : Function.Injective μ := (divide_cartier M G P e).1
  have nz : μ t ≠ 0 := (map_ne_zero_iff μ inj).mpr nt
  have bij : Function.Bijective (recognitionRestriction s H f) :=
    Scheme.Modules.bijective_pullbackGlobalSection_of_isIso_c f H
  obtain ⟨a,ha⟩ := bij.2 (μ t)
  refine ⟨a,fun zero => nz (ha.symm.trans ((congrArg (recognitionRestriction s H f) zero).trans
    (map_zero _))),?_⟩
  have val : pullbackGlobalSections f H a = (fixedResidualMultiply M P ≫ e.hom).app ⊤ t :=
    (pullbackGlobalSections_eq_pullbackSectionTop f H a).trans ha
  rw [← Stacks.Divisors.zeroScheme_pullback f H a,val]
  exact fixedResidual_zeroScheme_mul M G P e t nt

set_option maxHeartbeats 550000 in
/-- A residual section not vanishing identically along the exceptional
surface cuts an integral surface on this smooth threefold blowup. -/
theorem strict_prime [IsAlgClosed k] [CharZero k]
    (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s] [Smooth s]
    (dy : topologicalKrullDim Y = 3) {d : ℤ} (v : AtVolume s dy d)
    (I : Y.IdealSheafData) (di : topologicalKrullDim I.subscheme ≤ 1)
    [IsIntegral (blowUp I)] [IsIso (blowUpToBase I).c] [Smooth (blowUpToBase I ≫ s)]
    (dx : topologicalKrullDim (blowUp I) = 3) [IsIntegral (exceptionalIdeal I).subscheme]
    (de : topologicalKrullDim (exceptionalIdeal I).subscheme = 2)
    (M : (blowUp I).Modules) [Stacks.Ample.IsInvertibleModule (blowUp I) M] (r : ℕ)
    (e : M ⊗ divisorSheaf ((exceptionalIdeal I)^r) ≅
      (Scheme.Modules.pullback (blowUpToBase I)).obj (sheafDual (canonicalBundle s)))
    (t : Γ(M,⊤)) (nt : t ≠ 0) (live : pullbackGlobalSections (exceptionalIdeal I).subschemeι M t ≠ 0) :
    let D := zeroScheme (blowUp I) M t
    IsIntegral D.subscheme ∧ topologicalKrullDim D.subscheme = 2 := by
  let H := sheafDual (canonicalBundle s)
  let E := exceptionalIdeal I
  let D := zeroScheme (blowUp I) M t
  letI : IsIntegral Y := vy.toIsVariety.toIsIntegral
  letI : Stacks.Ample.IsInvertibleModule Y H := PanelG.threefoldAnticanonicalInvertible s dy
  letI cart : IsEffectiveCartierDivisor E := Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal I
  letI : IsEffectiveCartierDivisor (E^r) := Stacks.Divisors.isEffectiveCartierDivisor_pow cart r
  letI : IsEffectiveCartierDivisor D := isEffectiveCartierDivisor_zeroScheme_of_ne_zero M t nt
  obtain ⟨a,na,total⟩ := descend_section s (blowUpToBase I) H M (E^r) e t nt
  obtain ⟨gen,_,_⟩ := intrinsic_numbers s dy v.1 v.2.1 v.2.2.1
  let z := Stacks.SheafOfModules.sectionsOfTop H a
  have value : z.eval (op ⊤) = a := Stacks.SheafOfModules.sectionsOfTop_eval_top H a
  let J := zeroScheme Y H a
  letI : IsIntegral J.subscheme := by
    have prime := primitiveAmpleMember_isIntegral s dy H v.1 gen z (value.trans_ne na)
    rw [value] at prime
    exact prime
  letI : IsEffectiveCartierDivisor J := isEffectiveCartierDivisor_zeroScheme_of_ne_zero H a na
  have dj := (pure_surface s dy J).2
  have away : ¬ (E.support : Set (blowUp I)) ⊆ D.support := by
    intro sub
    have w := fixedPrime_nonvanishing E M t live
    exact (mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme M t _).mp w
      (sub (genericPoint E.subscheme).2)
  exact strict_integral I di (blowUpToBase I ≫ s) dx de J dj D away r total

end FanoThreefolds.PanelE.GenusBound.Conic
