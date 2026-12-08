import FanoThreefolds.PanelEPrimitiveSectionTests
import FanoThreefolds.IntrinsicFixedDivisors
import StacksFrontier.AlgebraicGeometry.Divisors.CanonicalSectionPairing
import StacksFrontier.AlgebraicGeometry.Picard.ClosedPointDegreeOne
import StacksFrontier.AlgebraicGeometry.SectionProduct.Tensor
import StacksFrontier.AlgebraicGeometry.Chow.TensorZeroScheme.Branches
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeTensorInf
import StacksFrontier.AlgebraicGeometry.CurveLocalRing.ClosedPointDivisor
import StacksFrontier.RingTheory.RegularLocalRing.Basic
import Mathlib.RingTheory.Filtration
import FanoThreefolds.PanelESectionPairSmooth
import FanoThreefolds.PanelBPencilPicard
import StacksFrontier.AlgebraicGeometry.NonvanishingPullback.GlobalSections
import FanoThreefolds.PanelEGenus

section
open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace
open Stacks.Divisors (IsEffectiveCartierDivisor divisorSheaf)

universe u
namespace FanoThreefolds.PanelE

@[instance_reducible] noncomputable local instance simpleBaseMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules := Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

@[instance_reducible] noncomputable local instance simpleBaseSymmetric (X : Scheme.{u}) :
    SymmetricCategory X.Modules := Stacks.SheafOfModules.sheafTensorSymmetric X.sheaf.obj X.ringCatSheaf.property

attribute [local instance] recognitionDivisorInvertible
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem simpleBasePullbackAt {X Y : Scheme.{u}} (i : Y ⟶ X) (H : X.Modules)
    [Stacks.Ample.IsInvertibleModule X H] (v : Γ(H,⊤)) (x : Y) :
    x ∈ Stacks.Ample.nonvanishingLocus ((Scheme.Modules.pullback i).obj H) (pullbackGlobalSections i H v) ↔
      i x ∈ Stacks.Ample.nonvanishingLocus H v := by
  letI := isInvertible_pullbackObj i H
  change x ∈ Stacks.NonvanishingOpen.nonvanishingOpen Y ((Scheme.Modules.pullback i).obj H)
    (pullbackGlobalSections i H v) ↔ i x ∈ Stacks.NonvanishingOpen.nonvanishingOpen X H v
  rw [Stacks.AlgebraicGeometry.GeneratingSectionsRestrict.nonvanishingOpen_pullbackGlobalSections]
  rfl

private theorem fixedAt (X : Scheme.{u}) (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L]
    (x : X) (closed : IsClosed ({x} : Set X)) :
    fixedCompleteBaseIdeal L ≤ Scheme.IdealSheafData.vanishingIdeal (⟨{x},closed⟩ : Closeds X) ↔
      ∀ a : Γ(L,⊤), x ∉ Stacks.Ample.nonvanishingLocus L a := by
  change (⨆ a : Γ(L,⊤), zeroScheme X L a) ≤ _ ↔ _
  rw [iSup_le_iff]
  apply forall_congr'
  intro a
  rw [← Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal]
  have h := mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme L a x
  constructor
  · intro incl nv
    exact (h.mp nv) (incl (show x ∈ (⟨{x},closed⟩ : Closeds X) from rfl))
  · intro absent y hy
    obtain rfl : y = x := hy
    by_contra off
    exact absent (h.mpr off)

private theorem homFactor_of_fixedDivisorSheaf {X : Scheme.{u}} (P : X.IdealSheafData)
    [IsEffectiveCartierDivisor P] (fixed : fixedCompleteBaseIdeal (divisorSheaf P) ≤ P) :
    ∀ b : 𝟙_ X.Modules ⟶ divisorSheaf P, ∃ d : 𝟙_ X.Modules ⟶ 𝟙_ X.Modules,
      d ≫ Stacks.Divisors.canonicalHom P = b := by
  let O : X.Modules := 𝟙_ X.Modules
  let T : X.Modules := divisorSheaf P
  let c : O ⟶ T := Stacks.Divisors.canonicalHom P
  letI : Stacks.Ample.IsInvertibleModule X O :=
    (Stacks.SheafOfModules.isInvertible_unit X.presheaf X.ringCatIsSheaf).toAlgebraicGeometry
  letI : Stacks.Ample.IsInvertibleModule X T := Stacks.Divisors.isInvertible_divisorSheaf P
  have norm : fixedResidualMultiply O P ≫ (λ_ T).hom = c := by
    change ((ρ_ (𝟙_ X.Modules)).inv ≫ (𝟙_ X.Modules) ◁ c) ≫ (λ_ T).hom = c
    rw [Category.assoc, leftUnitor_naturality, unitors_equal, Iso.inv_hom_id_assoc]
  have onto := (fixedResidual_sections_bijective O T P fixed (λ_ T)).surjective
  rw [norm] at onto
  intro b
  obtain ⟨r,hr⟩ := onto ((T.unitHomEquiv b).eval (op ⊤))
  let v := Stacks.SheafOfModules.sectionsOfTop O r
  refine ⟨O.unitHomEquiv.symm v,?_⟩
  have h := (Scheme.Modules.unitHomEquiv_symm_comp_eq_iff v (T.unitHomEquiv b) c).2
    (Scheme.Modules.sections_ext_of_eval_top (by
      change c.app ⊤ (v.eval (op ⊤)) = _
      exact (congrArg (c.app ⊤) (Stacks.SheafOfModules.sectionsOfTop_eval_top O r)).trans hr))
  exact h.trans (T.unitHomEquiv.symm_apply_apply b)

/-- If every section of O(P) vanishes on P, every map I_P→O extends across I_P→O.
This is tensor cancellation for the actual invertible ideal, with no integrality hypothesis. -/
theorem idealMapsExtend_of_fixedDivisorSheaf {X : Scheme.{u}} (P : X.IdealSheafData)
    [IsEffectiveCartierDivisor P] (fixed : fixedCompleteBaseIdeal (divisorSheaf P) ≤ P) :
    IdealMapsExtend P := by
  let O : X.Modules := 𝟙_ X.Modules
  let I : X.Modules := Stacks.Divisors.negativeTwist' P
  let T : X.Modules := divisorSheaf P
  let i : I ⟶ O := Stacks.IdealSheafSequence.divisorIdealMap P
  let c : O ⟶ T := Stacks.Divisors.canonicalHom P
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property I :=
    Stacks.Divisors.isInvertible_negativeTwist P
  let ev : T ⊗ I ≅ O := Stacks.SheafOfModules.Scheme.evaluationIso X I
  let F : X.Modules ⥤ X.Modules := MonoidalCategory.tensorRight I
  letI : F.IsEquivalence := Stacks.SheafOfModules.Invertible.tensorRightFunctor_isEquivalence
    X.presheaf X.ringCatSheaf.property I
  have pairing : (c ▷ I) ≫ ev.hom = (λ_ I).hom ≫ i :=
    Stacks.Divisors.tensorRightMap_canonicalSectionHom_comp_evaluation P
  intro raw
  let f : I ⟶ O := raw
  change ∃ d : O ⟶ O, i ≫ d = f
  let b : O ⟶ T := F.preimage ((λ_ I).hom ≫ f ≫ ev.inv)
  have eb : (b ▷ I) ≫ ev.hom = (λ_ I).hom ≫ f := by
    change F.map (F.preimage _) ≫ ev.hom = _
    rw [F.map_preimage, Category.assoc, Category.assoc, ev.inv_hom_id]
    exact congrArg (fun g : I ⟶ O => (λ_ I).hom ≫ g) (Category.comp_id f)
  obtain ⟨d,hd⟩ := homFactor_of_fixedDivisorSheaf P fixed b
  refine ⟨d,?_⟩
  change i ≫ d = f
  apply (Iso.cancel_iso_hom_left (λ_ I) (i ≫ d) f).mp
  calc (λ_ I).hom ≫ i ≫ d = (𝟙_ X.Modules) ◁ i ≫ (ρ_ (𝟙_ X.Modules)).hom ≫ d := by
          rw [← unitors_equal, leftUnitor_naturality_assoc]
       _ = (d ▷ I) ≫ (λ_ I).hom ≫ i := (Stacks.Monoidal.whiskerRight_leftUnitor_comp d i).symm
       _ = ((d ≫ c) ▷ I) ≫ ev.hom := by rw [comp_whiskerRight, Category.assoc, pairing]
       _ = (λ_ I).hom ≫ f := by rw [hd]; exact eb

/-- The invertible sheaf of a closed Cartier base point of the canonical system
has a genuine original-field global section that does not vanish at that point. -/
theorem canonicalBase_exists_pole (S : CohenMacaulayCurveSituation.{u}) [IsAlgClosed S.k]
    (L : S.X.Modules) [Stacks.Ample.IsInvertibleModule S.X L]
    (canonical : L ≅ Stacks.Duality.dualizingSheafOverField S.f) (x : S.X)
    (closed : IsClosed ({x} : Set S.X))
    (basepoint : ∀ a : Γ(L,⊤), x ∉ Stacks.Ample.nonvanishingLocus L a) :
    let P := (pointOfClosedPoint S.f x closed).ker
    ∀ _ : IsEffectiveCartierDivisor P,
      ∃ b : Γ(divisorSheaf P,⊤), x ∈ Stacks.Ample.nonvanishingLocus (divisorSheaf P) b := by
  classical
  intro P eff
  letI := eff
  let p := pointOfClosedPoint S.f x closed
  have reducedPoint : P = Scheme.IdealSheafData.vanishingIdeal (⟨{x},closed⟩ : Closeds S.X) := by
    have cl : Closeds.closure ({x} : Set S.X) = ⟨{x},closed⟩ := Closeds.ext closed.closure_eq
    exact (ker_pointOfClosedPoint_eq_vanishingIdeal S.k S.f closed).trans (congrArg _ cl)
  by_contra! all
  have fixed : fixedCompleteBaseIdeal (divisorSheaf P) ≤ P := by
    exact ((fixedAt _ _ x closed).2 all).trans_eq reducedPoint.symm
  have sur := S.surjective_pullbackSectionTop_subschemeι P L
    ((canonicalRestriction_iff_idealMapsExtend S L canonical P).2
      (idealMapsExtend_of_fixedDivisorSheaf P fixed))
  letI : IsClosedImmersion p := isClosedImmersion_pointOfClosedPoint S.k S.f closed
  have onto : Function.Surjective (pullbackSectionTop p L) := by
    rw [← Scheme.Hom.toImage_imageι p]
    exact surjective_pullbackSectionTop_comp_of_isIso _ _ L sur
  let N := (Scheme.Modules.pullback p).obj L
  letI : Stacks.Ample.IsInvertibleModule _ N := isInvertible_pullbackObj p L
  let y := IsLocalRing.closedPoint S.k
  obtain ⟨v,hv⟩ := exists_mem_nonvanishingLocus_of_subsingleton N y
  obtain ⟨a,ha⟩ := onto v
  have here : y ∈ Stacks.Ample.nonvanishingLocus N (pullbackGlobalSections p L a) := by
    rw [pullbackGlobalSections_eq_pullbackSectionTop,ha]; exact hv
  have on := (simpleBasePullbackAt p L a y).mp here
  exact basepoint a (by simpa only [p,pointOfClosedPoint_apply] using on)

private noncomputable def simpleBaseCancel {X : Scheme.{u}} (L : X.Modules)
    (P : X.IdealSheafData) [IsEffectiveCartierDivisor P] :
    ((L ⊗ Stacks.Divisors.negativeTwist' P) ⊗ divisorSheaf P) ≅ L := by
  let I : X.Modules := Stacks.Divisors.negativeTwist' P
  let T : X.Modules := divisorSheaf P
  letI : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 I :=
    Stacks.Divisors.isTensorInvertible_negativeTwist P
  exact (α_ L I T) ≪≫
    whiskerLeftIso L ((β_ I T) ≪≫ Stacks.SheafOfModules.Scheme.evaluationIso X I) ≪≫ ρ_ L

private theorem simpleBaseTensorInv {X : Scheme.{u}} (M N : X.Modules)
    [m : Stacks.Ample.IsInvertibleModule X M] [n : Stacks.Ample.IsInvertibleModule X N] :
    Stacks.Ample.IsInvertibleModule X (M ⊗ N) := by
  letI := Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ m
  letI := Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ n
  exact Stacks.InvertibleBridge.isInvertible_iff.mpr
    (Stacks.SheafOfModules.isInvertible_tensorSheaf X.presheaf X.ringCatSheaf.2 M N)

/-- A section nonzero at the marked point in one tensor factor transfers a base point
of the product to the other entire complete linear system. -/
theorem residualBaseAt_of_pole {X : Scheme.{u}} (M T L : X.Modules)
    [Stacks.Ample.IsInvertibleModule X M] [Stacks.Ample.IsInvertibleModule X T]
    [Stacks.Ample.IsInvertibleModule X L] (e : M ⊗ T ≅ L) (x : X)
    (base : ∀ a : Γ(L,⊤), x ∉ Stacks.Ample.nonvanishingLocus L a)
    (b : Γ(T,⊤)) (on : x ∈ Stacks.Ample.nonvanishingLocus T b) :
    ∀ w : Γ(M,⊤), x ∉ Stacks.Ample.nonvanishingLocus M w := by
  intro w hw
  let t := Stacks.Divisors.tensorSection M T ⊤ w b
  letI : Stacks.Ample.IsInvertibleModule X (M ⊗ T) := simpleBaseTensorInv M T
  apply base (e.hom.app ⊤ t)
  rw [Stacks.Ample.nonvanishingLocus_congr e t]
  exact (Stacks.SectionProduct.nonvanishingLocus_tensorSectionsAt M T w b).symm ▸
    (show x ∈ Stacks.Ample.nonvanishingLocus M w ∩ Stacks.Ample.nonvanishingLocus T b from ⟨hw,on⟩)

/-- The zero ideal of a pure tensor is the product of the two zero ideals on
any scheme. This includes zero sections and sections that are zero divisors. -/
theorem zeroSchemeTensor_productIdeals {X : Scheme.{u}} (M N : X.Modules)
    [Stacks.Ample.IsInvertibleModule X M] [Stacks.Ample.IsInvertibleModule X N]
    (a : Γ(M,⊤)) (b : Γ(N,⊤)) :
    letI : Stacks.Ample.IsInvertibleModule X (M ⊗ N) := simpleBaseTensorInv M N
    zeroScheme X (M ⊗ N) (Stacks.Divisors.tensorSection M N ⊤ a b) =
      zeroScheme X M a * zeroScheme X N b := by
  classical
  letI : Stacks.Ample.IsInvertibleModule X (M ⊗ N) := simpleBaseTensorInv M N
  choose U mem sub g w using (fun x : X => Stacks.Divisors.exists_affineOpens_generator_pair M N x ⊤ trivial)
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top U
    (eq_top_iff.2 fun x _ => TopologicalSpace.Opens.mem_iSup.2 ⟨x,mem x⟩)
  intro x
  let m := (g x).some
  let n := (w x).some
  obtain ⟨α,hα⟩ := Stacks.Divisors.exists_coord_of_generator M a m
  obtain ⟨β,hβ⟩ := Stacks.Divisors.exists_coord_of_generator N b n
  change _ = (zeroScheme X M a).ideal (U x) * (zeroScheme X N b).ideal (U x)
  have ha := AlgebraicGeometry.zeroScheme_ideal_eq_span_singleton_of_bijective_smul X M a
    (U x) (Stacks.Divisors.generatorVal M m) (Stacks.Divisors.bijective_smul_generator M m) α hα
  have hb := AlgebraicGeometry.zeroScheme_ideal_eq_span_singleton_of_bijective_smul X N b
    (U x) (Stacks.Divisors.generatorVal N n) (Stacks.Divisors.bijective_smul_generator N n) β hβ
  exact (Stacks.Divisors.zeroScheme_ideal_tensorSection_of_generators M N a b (U x)
    m n α β hα hβ).trans ((Ideal.span_singleton_mul_span_singleton α β).symm.trans
      (congrArg₂ (· * ·) ha hb).symm)

/-- With one global section of O(p) nonzero at p, every complete system fixed
there is fixed to every order. This only uses Cartier division and the above
scheme-theoretic product, so it also holds for reducible and nonreduced curves. -/
theorem fixedBasePoint_allPowers_of_pole {X : Scheme.{u}} (x : X) (hx : IsClosed ({x} : Set X))
    (P : X.IdealSheafData) [IsEffectiveCartierDivisor P]
    (red : P = Scheme.IdealSheafData.vanishingIdeal (⟨{x},hx⟩ : Closeds X))
    (b : Γ(divisorSheaf P,⊤)) (pole : x ∈ Stacks.Ample.nonvanishingLocus (divisorSheaf P) b)
    (n : ℕ) (L : X.Modules) [linv : Stacks.Ample.IsInvertibleModule X L]
    (base : ∀ t : Γ(L,⊤), x ∉ Stacks.Ample.nonvanishingLocus L t) :
    fixedCompleteBaseIdeal L ≤ P ^ n := by
  classical
  induction n generalizing L with
  | zero => simp
  | succ n ih =>
    let I := Stacks.Divisors.negativeTwist' P
    let T := divisorSheaf P
    let M := L ⊗ I
    letI : Stacks.Ample.IsInvertibleModule X I := Stacks.Divisors.isInvertible_negativeTwist P
    letI : Stacks.Ample.IsInvertibleModule X T := Stacks.Divisors.isInvertible_divisorSheaf P
    letI : Stacks.Ample.IsInvertibleModule X M := simpleBaseTensorInv L I
    let e : M ⊗ T ≅ L := simpleBaseCancel L P
    letI : Stacks.Ample.IsInvertibleModule X (M ⊗ T) := simpleBaseTensorInv M T
    have hL := ((fixedAt X L x hx).2 base).trans_eq red.symm
    have hM : fixedCompleteBaseIdeal M ≤ P ^ n := ih M (residualBaseAt_of_pole M T L e x base b pole)
    change (⨆ v : Γ(L,⊤), zeroScheme X L v) ≤ _
    apply iSup_le
    intro v
    obtain ⟨w,rfl⟩ := (fixedResidual_sections_bijective M L P hL e).surjective v
    have h := zeroScheme_eq_of_iso e (congrArg (fun z => e.hom.app ⊤ z) (fixedResidualMultiply_apply M P w).symm)
    change zeroScheme X (M ⊗ T) (Stacks.Divisors.tensorSection M T ⊤ w (Stacks.Divisors.divisorSheafGlobalSection P)) =
      zeroScheme X L ((fixedResidualMultiply M P ≫ e.hom).app ⊤ w) at h
    rw [← h,zeroSchemeTensor_productIdeals,Stacks.Divisors.zeroScheme_canonicalSection,pow_succ]
    exact mul_le_mul' ((le_iSup (fun v : Γ(M,⊤) => zeroScheme X M v) w).trans hM) le_rfl

/-- At an effective Cartier rational point in the base of the canonical system,
every actual global canonical section vanishes at least twice. The curve may be reducible. -/
theorem canonicalBase_le_pointIdealSquare (S : CohenMacaulayCurveSituation.{u}) [IsAlgClosed S.k]
    (L : S.X.Modules) [Stacks.Ample.IsInvertibleModule S.X L]
    (canonical : L ≅ Stacks.Duality.dualizingSheafOverField S.f) (x : S.X)
    (closed : IsClosed ({x} : Set S.X))
    (base : ∀ a : Γ(L,⊤), x ∉ Stacks.Ample.nonvanishingLocus L a) :
    let P := (pointOfClosedPoint S.f x closed).ker
    ∀ _ : IsEffectiveCartierDivisor P, fixedCompleteBaseIdeal L ≤ P ^ 2 := by
  intro P eff
  letI := eff
  obtain ⟨b,hb⟩ := canonicalBase_exists_pole S L canonical x closed base eff
  have red : P = Scheme.IdealSheafData.vanishingIdeal (⟨{x},closed⟩ : Closeds S.X) := by
    have cl : Closeds.closure ({x} : Set S.X) = ⟨{x},closed⟩ := Closeds.ext closed.closure_eq
    exact (ker_pointOfClosedPoint_eq_vanishingIdeal S.k S.f closed).trans (congrArg _ cl)
  exact fixedBasePoint_allPowers_of_pole x closed P red b hb 2 L base

private theorem simpleBasePointCartier {C : Scheme.{u}} [IsLocallyNoetherian C]
    (p : C) (closed : IsClosed ({p} : Set C))
    (uniform : ∃ g ∈ nonZeroDivisors (C.presheaf.stalk p), IsLocalRing.maximalIdeal (C.presheaf.stalk p) = Ideal.span {g}) :
    IsEffectiveCartierDivisor (Scheme.IdealSheafData.vanishingIdeal (⟨{p},closed⟩ : Closeds C)) := by
  apply Stacks.Divisors.isEffectiveCartierDivisor_of_stalk_isPrincipal_nonZeroDivisor
  intro y hy
  have z : y = p := by
    change y ∈ ((Scheme.IdealSheafData.vanishingIdeal (⟨{p},closed⟩ : Closeds C)).support : Set C) at hy
    rwa [Scheme.IdealSheafData.coe_support_vanishingIdeal] at hy
  subst y
  rw [AlgebraicGeometry.IdealSheafData.stalk_vanishingIdeal_singleton p closed]
  exact uniform

private theorem simpleBaseStalkMono {C : Scheme.{u}} {I J : C.IdealSheafData} (inc : I ≤ J)
    (x : C) : AlgebraicGeometry.IdealSheafData.stalk I x ≤ AlgebraicGeometry.IdealSheafData.stalk J x := by
  unfold AlgebraicGeometry.IdealSheafData.stalk
  exact iSup_mono fun U => iSup_mono fun h => Ideal.map_mono
    (f := (C.presheaf.germ U.1 x h).hom) (Scheme.IdealSheafData.ideal_mono inc U)

/-- At a regular closed base point of a possibly reducible canonical curve the
entire base ideal has zero stalk. In the one-dimensional local ring this follows
by division to every order and Krull intersection. -/
theorem canonicalBase_stalk_eq_bot (S : CohenMacaulayCurveSituation.{u}) [IsAlgClosed S.k]
    (L : S.X.Modules) [Stacks.Ample.IsInvertibleModule S.X L]
    (canonical : L ≅ Stacks.Duality.dualizingSheafOverField S.f) (x : S.X)
    (closed : IsClosed ({x} : Set S.X)) (reg : IsRegularLocalRing (S.X.presheaf.stalk x))
    (base : ∀ v : Γ(L,⊤), x ∉ Stacks.Ample.nonvanishingLocus L v) :
    AlgebraicGeometry.IdealSheafData.stalk (fixedCompleteBaseIdeal L) x = ⊥ := by
  let R := S.X.presheaf.stalk x
  letI : IsLocallyNoetherian S.X := LocallyOfFiniteType.isLocallyNoetherian S.f
  letI : IsRegularLocalRing R := reg
  letI : IsDomain R := IsRegularLocalRing.isDomain R
  let P := (pointOfClosedPoint S.f x closed).ker
  have red : P = Scheme.IdealSheafData.vanishingIdeal (⟨{x},closed⟩ : Closeds S.X) := by
    have cl : Closeds.closure ({x} : Set S.X) = ⟨{x},closed⟩ := Closeds.ext closed.closure_eq
    exact (ker_pointOfClosedPoint_eq_vanishingIdeal S.k S.f closed).trans (congrArg _ cl)
  have stalkP : AlgebraicGeometry.IdealSheafData.stalk P x = IsLocalRing.maximalIdeal R :=
    red ▸ AlgebraicGeometry.IdealSheafData.stalk_vanishingIdeal_singleton x closed
  apply bot_unique
  by_cases field : IsField R
  · have h := simpleBaseStalkMono (((fixedAt _ _ x closed).2 base).trans_eq red.symm) x
    rwa [stalkP,IsLocalRing.isField_iff_maximalIdeal_eq.mp field] at h
  · have dim : ringKrullDim R ≤ 1 := by
      refine le_trans ?_ S.dimension_one.le
      rw [topologicalKrullDim_eq_iSup_krullDimOfRing_stalk]
      exact le_iSup_of_le x le_rfl
    have cap : (Module.finrank (IsLocalRing.ResidueField R) (IsLocalRing.CotangentSpace R) : WithBot ℕ∞) ≤ 1 :=
      ((IsRegularLocalRing.iff_finrank_cotangentSpace R).mp reg).le.trans dim
    have atMost : Module.finrank (IsLocalRing.ResidueField R) (IsLocalRing.CotangentSpace R) ≤ 1 := by exact_mod_cast cap
    have nz : Module.finrank (IsLocalRing.ResidueField R) (IsLocalRing.CotangentSpace R) ≠ 0 :=
      fun h => field (IsLocalRing.finrank_cotangentSpace_eq_zero_iff.mp h)
    letI : IsDiscreteValuationRing R := IsLocalRing.finrank_CotangentSpace_eq_one_iff.mp (by omega)
    letI : IsEffectiveCartierDivisor P := by
      rw [red]
      exact simpleBasePointCartier x closed (Stacks.Divisors.exists_nonZeroDivisor_span_eq_maximalIdeal R)
    obtain ⟨b,hb⟩ := canonicalBase_exists_pole S L canonical x closed base (inferInstance : IsEffectiveCartierDivisor P)
    rw [← Ideal.iInf_pow_eq_bot_of_isLocalRing (IsLocalRing.maximalIdeal R) Ideal.IsPrime.ne_top']
    apply le_iInf
    intro n
    have h := simpleBaseStalkMono (fixedBasePoint_allPowers_of_pole x closed P red b hb n L base) x
    rwa [AlgebraicGeometry.IdealSheafData.stalk_pow,stalkP] at h

/-- In the original threefold, along any regular anticanonical section pair, an
original base point remains a base point of the *entire* canonical system on the
section curve, because both actual global-section restrictions are surjective. -/
theorem primitiveRegularPair_basepoint {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (d : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (anti : H ≅ sheafDual (canonicalBundle s)) (ample : Scheme.Modules.IsAmple X H)
    (t : H.sections) (reg : IsRegularSection _ _ t) :
    let D := zeroScheme X H (t.eval (op ⊤))
    let i := D.subschemeι
    let G := (Scheme.Modules.pullback i).obj H
    letI := isInvertible_pullbackObj i H
    ∀ z : G.sections, IsRegularSection _ _ z →
      let j := (zeroScheme D.subscheme G (z.eval (op ⊤))).subschemeι
      let L := (Scheme.Modules.pullback j).obj G
      ∀ y : _, (∀ v : Γ(H,⊤), i (j y) ∉ Stacks.Ample.nonvanishingLocus H v) →
        ∀ w : Γ(L,⊤), y ∉ Stacks.Ample.nonvanishingLocus L w := by
  intro D i G
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj i H
  intro z hz j L y base w hw
  obtain ⟨rs,rt⟩ := anticanonicalPairPowerRestrictions s d H anti ample t reg z hz 1
  obtain ⟨q,hq⟩ := DegreeOneResume.restrictionSurjectiveOfIso j (Stacks.Ample.tensorPowModuleOneIso D.subscheme G) rt w
  obtain ⟨v,hv⟩ := DegreeOneResume.restrictionSurjectiveOfIso i (Stacks.Ample.tensorPowModuleOneIso X H) rs q
  apply base v
  apply (simpleBasePullbackAt i H v (j y)).mp
  rw [hv]
  exact (simpleBasePullbackAt j G q y).mp (by rw [hq]; exact hw)

/-- Scheme-theoretically, on a regular anticanonical section pair over k, any
closed regular point above the original base locus has zero stalk of the
restricted complete base ideal. No global integrality of either cut is required. -/
theorem primitiveRegularPair_fixedStalk {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (d : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (anti : H ≅ sheafDual (canonicalBundle s)) (ample : Scheme.Modules.IsAmple X H)
    (t : H.sections) (reg : IsRegularSection _ _ t) :
    let D := zeroScheme X H (t.eval (op ⊤))
    let i := D.subschemeι
    let G := (Scheme.Modules.pullback i).obj H
    letI := isInvertible_pullbackObj i H
    ∀ z : G.sections, IsRegularSection _ _ z →
      let C := zeroScheme D.subscheme G (z.eval (op ⊤))
      let j := C.subschemeι
      let L := (Scheme.Modules.pullback j).obj G
      ∀ y : C.subscheme, IsClosed ({y} : Set C.subscheme) → IsRegularLocalRing (C.subscheme.presheaf.stalk y) →
      topologicalKrullDim C.subscheme = 1 →
      (∀ v : Γ(H,⊤), i (j y) ∉ Stacks.Ample.nonvanishingLocus H v) →
      AlgebraicGeometry.IdealSheafData.stalk (fixedCompleteBaseIdeal L) y = ⊥ := by
  intro D i G
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj i H
  intro z hz C j L y closed regy dim base
  let q := j ≫ i ≫ s
  letI : Stacks.Ample.IsInvertibleModule C.subscheme L := isInvertible_pullbackObj j G
  letI : IsProper q := properPairCutProjection s D C
  letI := fixedConstants_iso q (anticanonicalSectionCurveRanks s d H anti ample t reg z hz).1
  let S : CohenMacaulayCurveSituation := {k := k, X := C.subscheme, f := q, dimension_one := dim}
  obtain ⟨canonical⟩ := anticanonicalPairDualizing s d H anti t reg z hz
  exact canonicalBase_stalk_eq_bot S L canonical.symm y closed regy
    (primitiveRegularPair_basepoint s d H anti ample t reg z hz y base)

open IsLocalRing
open Stacks.Chow.BertiniChain (familyCut)
open Stacks.ImmersionEvaluationSurjective (baseGerm)

private theorem simpleBasePairGermKernel {X D C : Scheme.{u}} (i : D ⟶ X) (j : C ⟶ D)
    (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A] (y : C)
    (U : X.affineOpens) (hy : i (j y) ∈ U.1) (e : Γ(A,U.1) ≃ₗ[Γ(X,U.1)] Γ(X,U.1))
    (base : AlgebraicGeometry.IdealSheafData.stalk
      (fixedCompleteBaseIdeal ((Scheme.Modules.pullback j).obj ((Scheme.Modules.pullback i).obj A))) y = ⊥)
    (v : Γ(A,⊤)) : pairFrameGerm A U e (i (j y)) hy v ∈ RingHom.ker ((j ≫ i).stalkMap y).hom := by
  let G := (Scheme.Modules.pullback i).obj A
  let L := (Scheme.Modules.pullback j).obj G
  letI : Stacks.Ample.IsInvertibleModule D G := isInvertible_pullbackObj i A
  letI : Stacks.Ample.IsInvertibleModule C L := isInvertible_pullbackObj j G
  let v' := pullbackGlobalSections j G (pullbackGlobalSections i A v)
  have zero : AlgebraicGeometry.IdealSheafData.stalk (zeroScheme C L v') y ≤ ⊥ :=
    (simpleBaseStalkMono (le_iSup (fun z : Γ(L,⊤) => zeroScheme C L z) v') y).trans_eq base
  have model : zeroScheme C L v' = ((zeroScheme X A v).comap i).comap j := by
    change zeroScheme C ((Scheme.Modules.pullback j).obj G)
      (pullbackGlobalSections j G (pullbackGlobalSections i A v)) = _
    exact (Stacks.Divisors.zeroScheme_pullback j G (pullbackGlobalSections i A v)).trans
      (congrArg (fun I : D.IdealSheafData => I.comap j) (Stacks.Divisors.zeroScheme_pullback i A v))
  rw [model,AlgebraicGeometry.IdealSheafData.stalk_comap,AlgebraicGeometry.IdealSheafData.stalk_comap] at zero
  have mem : pairFrameGerm A U e (i (j y)) hy v ∈ AlgebraicGeometry.IdealSheafData.stalk (zeroScheme X A v) (i (j y)) := by
    rw [Stacks.Divisors.stalk_zeroScheme_eq_span_germ A v U e _ rfl (i (j y)) hy]
    exact Ideal.mem_span_singleton_self _
  rw [Scheme.Hom.stalkMap_comp]
  exact zero (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ mem))

private theorem simpleBaseJetOfPairSpan {k R : Type*} [Field k] [CommRing R] [IsLocalRing R] [Algebra k R]
    (res : ∀ t : R, ∃ c : k, t - algebraMap k R c ∈ maximalIdeal R)
    (v : Fin 2 → R) (mem : ∀ i, v i ∈ maximalIdeal R) (z : R)
    (hz : z ∈ Ideal.span (Set.range v)) :
    let π := Ideal.Quotient.mkₐ k (maximalIdeal R ^ 2)
    π z ∈ Submodule.span k {π (v 0),π (v 1)} := by
  intro π
  have range : Set.range v = {v 0,v 1} := by
    ext a
    constructor
    · rintro ⟨i,rfl⟩; fin_cases i <;> simp
    · rintro (rfl | rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
  rw [range] at hz
  obtain ⟨a,b,hab⟩ := Submodule.mem_span_pair.mp hz
  change a * v 0 + b * v 1 = z at hab
  have scal (r : R) (i : Fin 2) : ∃ c : k, π (r * v i) = c • π (v i) := by
    obtain ⟨c,hc⟩ := res r
    refine ⟨c,?_⟩
    have h : π ((r - algebraMap k R c)*v i) = 0 := by
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      rw [pow_two]
      exact Ideal.mul_mem_mul hc (mem i)
    rw [sub_mul,map_sub,sub_eq_zero] at h
    exact h.trans (by rw [map_mul,π.commutes,Algebra.smul_def])
  obtain ⟨u,hu⟩ := scal a 0
  obtain ⟨w,hw⟩ := scal b 1
  exact Submodule.mem_span_pair.mpr ⟨u,w,by rw [← hu,← hw,← map_add,hab]⟩

theorem simpleBasePairIdeal {X : Scheme.{u}} (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    (w : Fin 2 → Γ(A,⊤)) (t : A.sections) (ev : t.eval (op ⊤) = w 0) :
    let D := zeroScheme X A (t.eval (op ⊤))
    let i := D.subschemeι
    let G := (Scheme.Modules.pullback i).obj A
    let z := Stacks.SheafOfModules.sectionsOfTop G (pullbackGlobalSections i A (w 1))
    let C := zeroScheme D.subscheme G (z.eval (op ⊤))
    (C.subschemeι ≫ i).ker = familyCut A w := by
  intro D i G z C
  let J := zeroScheme X A (w 1)
  have cuts : C = J.comap i := by
    change zeroScheme D.subscheme G (z.eval (op ⊤)) = _
    rw [Stacks.SheafOfModules.sectionsOfTop_eval_top]
    exact Stacks.Divisors.zeroScheme_pullback i A (w 1)
  have plus : familyCut A w = D ⊔ J := by
    have two (I : Fin 2 → X.IdealSheafData) : (⨆ a, I a) = I 0 ⊔ I 1 := by
      refine le_antisymm (iSup_le fun a => ?_) (sup_le (le_iSup I 0) (le_iSup I 1))
      fin_cases a <;> first | exact le_sup_left | exact le_sup_right
    rw [familyCut,two]
    change zeroScheme X A (w 0) ⊔ J = zeroScheme X A (t.eval (op ⊤)) ⊔ J
    rw [ev]
  obtain ⟨e,h⟩ := FanoThreefolds.PanelB.DegreeBound.pencilBase_nestedIso D J C cuts
  have tri : e.inv ≫ (D ⊔ J).subschemeι = C.subschemeι ≫ i := by rw [← h,e.inv_hom_id_assoc]
  exact (congrArg Scheme.Hom.ker tri).symm.trans
    ((Scheme.Hom.ker_comp_of_isIso e.inv (D ⊔ J).subschemeι).trans ((D ⊔ J).ker_subschemeι.trans plus.symm))

/-- Three independent actual first jets at an original anticanonical base point
would give a regular pair whose stalk kills the third germ. Thus no three
sections have independent jets on the original primitive threefold. -/
theorem primitiveBasePoint_noThreeIndependentJets {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (d : topologicalKrullDim X = 3) (A : X.Modules) [inv : Stacks.Ample.IsInvertibleModule X A]
    (anti : A ≅ sheafDual (canonicalBundle s)) (ample : Scheme.Modules.IsAmple X A)
    (gen : Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass A inv)))
    (x : X) (closed : IsClosed ({x} : Set X))
    (base : ∀ v : Γ(A,⊤), x ∉ Stacks.Ample.nonvanishingLocus A v) (v : Fin 3 → Γ(A,⊤)) :
    letI : Algebra k (X.presheaf.stalk x) := (baseGerm s x).toAlgebra
    ¬ LinearIndependent k (originalTripleJet A v x) := by
  classical
  let R := X.presheaf.stalk x
  letI : Algebra k R := (baseGerm s x).toAlgebra
  let ℓ := originalTripleJet A v x
  intro independent
  have ind : LinearIndependent k ℓ := independent
  have fst : ℓ 0 ≠ 0 := ind.ne_zero 0
  have snd : ℓ 1 ∉ k ∙ ℓ 0 := by
    simpa only [Set.image_singleton] using ind.notMem_span_image (s := ({0} : Set (Fin 3)))
      (x := 1) (by decide)
  have thd : ℓ 2 ∉ Submodule.span k {ℓ 0,ℓ 1} := by
    simpa only [Set.image_insert_eq,Set.image_singleton] using ind.notMem_span_image
      (s := ({0,1} : Set (Fin 3))) (x := 2) (by decide)
  let p : Fin 2 → k := fun _ => 0
  let w := originalPairSections s A v p
  have independentPair : OriginalPairHasIndependentJets s A v p x := by
    simpa only [OriginalPairHasIndependentJets,p,zero_smul,sub_zero,ℓ] using And.intro fst snd
  obtain ⟨one,two⟩ := originalPair_independent_in_sections s A v p x independentPair
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  let t := Stacks.SheafOfModules.sectionsOfTop A (w 0)
  have ev : t.eval (op ⊤) = w 0 := Stacks.SheafOfModules.sectionsOfTop_eval_top _ _
  have reg := isRegularSection_of_eval_top_ne_zero A t (ev.trans_ne one)
  let D := zeroScheme X A (t.eval (op ⊤))
  let i := D.subschemeι
  let G := (Scheme.Modules.pullback i).obj A
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj i A
  let z := Stacks.SheafOfModules.sectionsOfTop G (pullbackGlobalSections i A (w 1))
  let C := zeroScheme D.subscheme G (z.eval (op ⊤))
  let j := C.subschemeι
  let m := j ≫ i
  letI : IsClosedImmersion i := IsClosedImmersion.instSubschemeι D
  letI : IsClosedImmersion j := IsClosedImmersion.instSubschemeι C
  letI : IsClosedImmersion m := MorphismProperty.comp_mem (@IsClosedImmersion) j i inferInstance inferInstance
  have ideal : m.ker = familyCut A w := simpleBasePairIdeal A w t ev
  have rz : IsRegularSection _ _ z := primitiveAnticanonical_regularSecond s d A anti ample gen t (ev.trans_ne one)
    (w 1) (by simpa only [ev] using two)
  have on : ∀ a : Γ(A,⊤), x ∈ (zeroScheme X A a).support :=
    fun a => not_not.mp (fun absent => base a ((mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme A a x).mpr absent))
  let xD : D.subscheme := ⟨x,on _⟩
  have wzero : xD ∉ Stacks.Ample.nonvanishingLocus G (pullbackGlobalSections i A (w 1)) :=
    fun hv => base (w 1) ((simpleBasePullbackAt i A (w 1) xD).mp hv)
  have inC : xD ∈ C.support := by
    change xD ∈ (zeroScheme _ G (z.eval (op ⊤))).support
    rw [Stacks.SheafOfModules.sectionsOfTop_eval_top]
    exact not_not.mp (fun h => wzero ((mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme G _ xD).mpr h))
  let y : C.subscheme := ⟨xD,inC⟩
  have closedY : IsClosed ({y} : Set C.subscheme) := by
    have eq : m ⁻¹' ({x} : Set X) = {y} := by
      ext q
      change m q = m y ↔ q = y
      exact m.isClosedEmbedding.injective.eq_iff
    exact eq ▸ closed.preimage m.continuous
  let f := pairFrameAt A x
  have regy : IsRegularLocalRing (C.subscheme.presheaf.stalk y) :=
    originalPair_regularAt_of_independentJets s A v p m ideal y closed f.chart f.mem f.equiv
      independentPair.1 independentPair.2
  letI : Nonempty C.subscheme := ⟨y⟩
  letI : IsIntegral D.subscheme := primitiveAmpleMember_isIntegral s d A ample gen t (ev.trans_ne one)
  have dD := topologicalKrullDim_subscheme_of_isEffectiveCartierDivisor k s D
    ((isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X A t).2 reg) (d := 2) d
  have dC := topologicalKrullDim_subscheme_of_isEffectiveCartierDivisor k (i ≫ s) C
    ((isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection D.subscheme G z).2 rz) (d := 1) dD
  have germs := primitiveRegularPair_fixedStalk s d A anti ample t reg z rz y closedY regy dC base
  let g (n : Fin 2) : R := pairFrameGerm A f.chart f.equiv x f.mem (w n)
  let c : R := pairFrameGerm A f.chart f.equiv x f.mem (v 2)
  let φ := (m.stalkMap y).hom
  have K : RingHom.ker φ = Ideal.span (Set.range g) := by
    rw [← AlgebraicGeometry.IdealSheafData.stalk_ker_of_isClosedImmersion m y,ideal]
    exact Stacks.Chow.BertiniChain.stalk_familyCut_eq_span A w x f.chart f.mem f.equiv
  have gc : c ∈ Ideal.span (Set.range g) :=
    K ▸ simpleBasePairGermKernel i j A y f.chart f.mem f.equiv germs (v 2)
  have gm (n : Fin 2) : g n ∈ maximalIdeal R := by
    apply IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top φ)
    rw [K]
    exact Ideal.subset_span ⟨n,rfl⟩
  have rational (r : R) : ∃ b : k, r - algebraMap k R b ∈ maximalIdeal R := by
    have sur : Function.Surjective (algebraMap k (ResidueField R)) :=
      (bijective_algebraMap_residueField_of_isClosed s x closed).2
    obtain ⟨b,hb⟩ := sur (residue R r)
    refine ⟨b,Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
    change algebraMap R (ResidueField R) (r - algebraMap k R b) = 0
    rw [map_sub, ← IsScalarTower.algebraMap_apply k R (ResidueField R),hb,ResidueField.algebraMap_eq R,sub_self]
  have span := simpleBaseJetOfPairSpan rational g gm c gc
  have original (a : Fin 2) : Ideal.Quotient.mkₐ k (maximalIdeal R ^ 2) (g a) = ℓ a.castSucc := by
    change pairFrameJet A f.chart f.equiv x f.mem (originalPairSections s A v p a) = ℓ a.castSucc
    rw [originalPair_frameJet]
    simp only [p,zero_smul,sub_zero]
    rfl
  apply thd
  change ℓ 2 ∈ Submodule.span k {Ideal.Quotient.mkₐ k (maximalIdeal R ^ 2) (g 0),
    Ideal.Quotient.mkₐ k (maximalIdeal R ^ 2) (g 1)} at span
  have cz : (0 : Fin 2).castSucc = (0 : Fin 3) := by decide
  have co : (1 : Fin 2).castSucc = (1 : Fin 3) := by decide
  simp only [original, cz, co] at span
  exact span

/-- The complete original-system first-jet map at a closed base point of the
primitive anticanonical bundle has rank at most two. -/
theorem primitiveBasePoint_jetRank_le_two {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (d : topologicalKrullDim X = 3) (A : X.Modules) [inv : Stacks.Ample.IsInvertibleModule X A]
    (anti : A ≅ sheafDual (canonicalBundle s)) (ample : Scheme.Modules.IsAmple X A)
    (gen : Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass A inv)))
    (x : X) (closed : IsClosed ({x} : Set X))
    (base : ∀ v : Γ(A,⊤), x ∉ Stacks.Ample.nonvanishingLocus A v) :
    letI : Algebra k (X.presheaf.stalk x) := (baseGerm s x).toAlgebra
    Module.finrank k (LinearMap.range (globalPairJetLinear s A x (pairFrameAt A x))) ≤ 2 := by
  classical
  letI : Algebra k (X.presheaf.stalk x) := (baseGerm s x).toAlgebra
  let f := globalPairJetLinear s A x (pairFrameAt A x)
  change Module.finrank k (LinearMap.range f) ≤ 2
  by_contra! high
  obtain ⟨w,ind⟩ := exists_linearIndependent_of_le_finrank (R := k) (M := LinearMap.range f)
    (show 3 ≤ Module.finrank k (LinearMap.range f) by omega)
  choose v hv using (fun n => (w n).property)
  have lin := ind.map_injOn (LinearMap.range f).subtype (Subtype.val_injective.injOn)
  apply primitiveBasePoint_noThreeIndependentJets s d A anti ample gen x closed base v
  have eq : originalTripleJet A v x = (LinearMap.range f).subtype ∘ w := funext (fun n => hv n)
  exact eq ▸ lin

end FanoThreefolds.PanelE
end

section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Stacks.Chow.BertiniChain (familyCut)
open Stacks.ImmersionEvaluationSurjective (baseGerm)
open Stacks.NonvanishingPullback (preimage_nonvanishingLocus_pullbackGlobalSections)

universe u

namespace FanoThreefolds.PanelE

attribute [local instance] recognitionDivisorInvertible
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The defining stalk ideal at a generalization is the extension of the stalk ideal at the
specialization. Both are calculated on the same affine neighborhood of the specialization. -/
theorem idealStalk_generization {X : Scheme.{u}} (I : X.IdealSheafData)
    {a b : X} (h : a ⤳ b) :
    AlgebraicGeometry.IdealSheafData.stalk I a =
      (AlgebraicGeometry.IdealSheafData.stalk I b).map (X.presheaf.stalkSpecializes h).hom := by
  obtain ⟨_, ⟨U,hU,rfl⟩, hb, _⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ b) isOpen_univ
  let V : X.affineOpens := ⟨U,hU⟩
  have ha : a ∈ V.1 := h.mem_open V.1.isOpen hb
  have comp : (X.presheaf.stalkSpecializes h).hom.comp (X.presheaf.germ V.1 b hb).hom =
      (X.presheaf.germ V.1 a ha).hom :=
    congrArg CommRingCat.Hom.hom (X.presheaf.germ_stalkSpecializes hb h)
  rw [AlgebraicGeometry.IdealSheafData.stalk_eq_map_germ I a V ha,
    AlgebraicGeometry.IdealSheafData.stalk_eq_map_germ I b V hb, Ideal.map_map, comp]

private theorem primitiveBaseCurve_sections {C : Scheme.{u}} (L : C.Modules)
    [Stacks.Ample.IsInvertibleModule C L] {a b : C} (spec : a ⤳ b)
    (zero : AlgebraicGeometry.IdealSheafData.stalk (fixedCompleteBaseIdeal L) b = ⊥)
    (w : Γ(L,⊤)) : a ∉ Stacks.Ample.nonvanishingLocus L w := by
  have z : AlgebraicGeometry.IdealSheafData.stalk (fixedCompleteBaseIdeal L) a = ⊥ := by
    rw [idealStalk_generization (fixedCompleteBaseIdeal L) spec, zero, Ideal.map_bot]
  have incl : zeroScheme C L w ≤ fixedCompleteBaseIdeal L :=
    le_iSup (fun v : Γ(L,⊤) => zeroScheme C L v) w
  have zw := bot_unique ((AlgebraicGeometry.IdealSheafData.stalk_mono incl a).trans_eq z)
  intro live
  have unit := (AlgebraicGeometry.IdealSheafData.stalk_eq_top_iff_not_mem_support
    (zeroScheme C L w) a).2 ((mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme L w a).mp live)
  exact bot_ne_top (zw.symm.trans unit)

/-- A component through any point of an effective Cartier divisor on an integral surface
has dimension one. Its generic point remains the generic point of a curve in a closed
ambient embedding. -/
private theorem primitiveBaseCurve_generic {k : Type u} [Field k] {Y X : Scheme.{u}}
    (s : Y ⟶ Spec (.of k)) [LocallyOfFiniteType s] [IsIntegral Y]
    (dim : topologicalKrullDim Y = 2) (C : Y.IdealSheafData)
    (cart : Stacks.Divisors.IsEffectiveCartierDivisor C) (m : C.subscheme ⟶ X) [IsClosedImmersion m]
    (y : C.subscheme) :
    ∃ η : C.subscheme, η ⤳ y ∧ topologicalKrullDim (closure ({m η} : Set X)) = 1 := by
  let W : irreducibleComponents C.subscheme :=
    ⟨irreducibleComponent y, irreducibleComponent_mem_irreducibleComponents y⟩
  let η := (genericPoints.ofComponent W).1
  have cutDim : topologicalKrullDim W.1 = 1 := fixedCartier_componentDimension s 1
    (fun z => (topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k Y s z).symm.trans dim)
    C cart W
  have localDim : topologicalKrullDim (closure ({η} : Set C.subscheme)) = 1 := by
    rw [(genericPoints.isGenericPoint_ofComponent W).def]
    exact cutDim
  have image : m '' closure ({η} : Set C.subscheme) = closure ({m η} : Set X) := by
    simpa only [Set.image_singleton] using
      (m.isClosedMap.closure_image_eq_of_continuous m.continuous ({η} : Set C.subscheme)).symm
  let e := (m.isEmbedding.homeomorphImage (closure ({η} : Set C.subscheme))).trans
    (Homeomorph.setCongr image)
  exact ⟨η, (genericPoints.isGenericPoint_ofComponent W).specializes
    (show y ∈ W.1 from mem_irreducibleComponent),
    (e.isHomeomorph.topologicalKrullDim_eq _).symm.trans localDim⟩

private theorem primitiveBaseCurve_pullbackPoint {X Y : Scheme.{u}} (i : Y ⟶ X)
    (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A] (v : Γ(A,⊤)) (y : Y) :
    y ∈ Stacks.Ample.nonvanishingLocus ((Scheme.Modules.pullback i).obj A)
      (pullbackGlobalSections i A v) ↔ i y ∈ Stacks.Ample.nonvanishingLocus A v := by
  have sets := preimage_nonvanishingLocus_pullbackGlobalSections i A v
  exact ⟨fun h => sets.ge h, fun h => sets.le h⟩

private theorem primitiveBaseCurve_image_of_fixedStalk {k : Type u} [Field k] {Y X : Scheme.{u}}
    (sY : Y ⟶ Spec (.of k)) [LocallyOfFiniteType sY] [IsIntegral Y] (i : Y ⟶ X)
    [IsClosedImmersion i] (dimY : topologicalKrullDim Y = 2) (C : Y.IdealSheafData)
    (cart : Stacks.Divisors.IsEffectiveCartierDivisor C) (y : C.subscheme)
    (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A] :
    let G := (Scheme.Modules.pullback i).obj A
    letI : Stacks.Ample.IsInvertibleModule Y G := isInvertible_pullbackObj i A
    let L := (Scheme.Modules.pullback C.subschemeι).obj G
    letI : Stacks.Ample.IsInvertibleModule C.subscheme L := isInvertible_pullbackObj C.subschemeι G
    AlgebraicGeometry.IdealSheafData.stalk (fixedCompleteBaseIdeal L) y = ⊥ →
    ∃ η : X, η ⤳ i (C.subschemeι y) ∧ topologicalKrullDim (closure ({η} : Set X)) = 1 ∧
      ∀ a : Γ(A,⊤), η ∉ Stacks.Ample.nonvanishingLocus A a := by
  intro G
  letI : Stacks.Ample.IsInvertibleModule Y G := isInvertible_pullbackObj i A
  intro L
  letI : Stacks.Ample.IsInvertibleModule C.subscheme L := isInvertible_pullbackObj C.subschemeι G
  intro germs
  let m := C.subschemeι ≫ i
  letI : IsClosedImmersion m :=
    MorphismProperty.comp_mem (@IsClosedImmersion) C.subschemeι i (IsClosedImmersion.instSubschemeι C) inferInstance
  obtain ⟨η,spec,dimη⟩ := primitiveBaseCurve_generic sY dimY C cart m y
  have specializes : m η ⤳ m y := spec.map m.continuous
  refine ⟨m η,specializes,dimη,?_⟩
  intro a live
  let r := pullbackGlobalSections i A a
  have lr : C.subschemeι η ∈ Stacks.Ample.nonvanishingLocus G r :=
    (primitiveBaseCurve_pullbackPoint i A a (C.subschemeι η)).2 live
  exact primitiveBaseCurve_sections L spec germs (pullbackGlobalSections C.subschemeι G r)
    ((primitiveBaseCurve_pullbackPoint C.subschemeι G r η).2 lr)

set_option maxHeartbeats 1400000 in
/-- Two independent first jets of original sections at a base point force a base curve
through it. The generic point is a point of the original threefold over the original field. -/
theorem primitiveBasePoint_exists_baseCurve_of_pairJets {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (d : topologicalKrullDim X = 3) (A : X.Modules) [inv : Stacks.Ample.IsInvertibleModule X A]
    (anti : A ≅ sheafDual (canonicalBundle s)) (ample : Scheme.Modules.IsAmple X A)
    (gen : Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass A inv)))
    (x : X) (closed : IsClosed ({x} : Set X))
    (base : ∀ v : Γ(A,⊤), x ∉ Stacks.Ample.nonvanishingLocus A v)
    (v : Fin 3 → Γ(A,⊤)) (p : Fin 2 → k) (ind : OriginalPairHasIndependentJets s A v p x) :
    ∃ η : X, η ⤳ x ∧ topologicalKrullDim (closure ({η} : Set X)) = 1 ∧
      ∀ w : Γ(A,⊤), η ∉ Stacks.Ample.nonvanishingLocus A w := by
  classical
  let w := originalPairSections s A v p
  obtain ⟨one,two⟩ := originalPair_independent_in_sections s A v p x ind
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  let t := Stacks.SheafOfModules.sectionsOfTop A (w 0)
  have ev : t.eval (op ⊤) = w 0 := Stacks.SheafOfModules.sectionsOfTop_eval_top _ _
  have reg := isRegularSection_of_eval_top_ne_zero A t (ev.trans_ne one)
  let D := zeroScheme X A (t.eval (op ⊤))
  let i := D.subschemeι
  let G := (Scheme.Modules.pullback i).obj A
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj i A
  let z := Stacks.SheafOfModules.sectionsOfTop G (pullbackGlobalSections i A (w 1))
  let C := zeroScheme D.subscheme G (z.eval (op ⊤))
  let j := C.subschemeι
  let m := j ≫ i
  letI : IsClosedImmersion i := IsClosedImmersion.instSubschemeι D
  letI : IsClosedImmersion j := IsClosedImmersion.instSubschemeι C
  letI : IsClosedImmersion m := MorphismProperty.comp_mem (@IsClosedImmersion) j i inferInstance inferInstance
  have ideal : m.ker = familyCut A w := simpleBasePairIdeal A w t ev
  have rz : IsRegularSection _ _ z := primitiveAnticanonical_regularSecond s d A anti ample gen t (ev.trans_ne one)
    (w 1) (by simpa only [ev] using two)
  have on (a : Γ(A,⊤)) : x ∈ (zeroScheme X A a).support :=
    not_not.mp (fun off => base a ((mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme A a x).mpr off))
  let xD : D.subscheme := ⟨x, on _⟩
  have wzero : xD ∉ Stacks.Ample.nonvanishingLocus G (pullbackGlobalSections i A (w 1)) :=
    fun h => base (w 1) ((primitiveBaseCurve_pullbackPoint i A (w 1) xD).1 h)
  have inC : xD ∈ C.support := by
    change xD ∈ (zeroScheme _ G (z.eval (op ⊤))).support
    rw [Stacks.SheafOfModules.sectionsOfTop_eval_top]
    exact not_not.mp (fun h => wzero ((mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme G _ xD).mpr h))
  let y : C.subscheme := ⟨xD, inC⟩
  have closedY : IsClosed ({y} : Set C.subscheme) := by
    have pre : m ⁻¹' ({x} : Set X) = {y} := by
      ext q
      change m q = m y ↔ q = y
      exact m.isClosedEmbedding.injective.eq_iff
    exact pre ▸ closed.preimage m.continuous
  let f := pairFrameAt A x
  have regy : IsRegularLocalRing (C.subscheme.presheaf.stalk y) :=
    originalPair_regularAt_of_independentJets s A v p m ideal y closed f.chart f.mem f.equiv ind.1 ind.2
  letI : Nonempty C.subscheme := ⟨y⟩
  letI : IsIntegral D.subscheme := primitiveAmpleMember_isIntegral s d A ample gen t (ev.trans_ne one)
  letI : LocallyOfFiniteType (i ≫ s) := locallyOfFiniteType_comp i s
  have dD := topologicalKrullDim_subscheme_of_isEffectiveCartierDivisor k s D
    ((isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X A t).2 reg) (d := 2) d
  have cart : Stacks.Divisors.IsEffectiveCartierDivisor C :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection D.subscheme G z).2 rz
  have dC := topologicalKrullDim_subscheme_of_isEffectiveCartierDivisor k (i ≫ s) C cart (d := 1) dD
  let L := (Scheme.Modules.pullback j).obj G
  letI : Stacks.Ample.IsInvertibleModule C.subscheme L := isInvertible_pullbackObj j G
  have xy : i (j y) = x := rfl
  have byY : ∀ a : Γ(A,⊤), i (j y) ∉ Stacks.Ample.nonvanishingLocus A a := xy.symm ▸ base
  have germs : AlgebraicGeometry.IdealSheafData.stalk (fixedCompleteBaseIdeal L) y = ⊥ :=
    primitiveRegularPair_fixedStalk s d A anti ample t reg z rz y closedY regy dC byY
  have image := primitiveBaseCurve_image_of_fixedStalk (i ≫ s) i dD C cart y A germs
  exact xy ▸ image

/-- A base point where the first-jet map has rank at least two lies on a one-dimensional
closed subset whose generic point belongs to the complete original base locus. -/
theorem primitiveBasePoint_exists_baseCurve_of_jetRank {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (d : topologicalKrullDim X = 3) (A : X.Modules) [inv : Stacks.Ample.IsInvertibleModule X A]
    (anti : A ≅ sheafDual (canonicalBundle s)) (ample : Scheme.Modules.IsAmple X A)
    (gen : Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass A inv)))
    (x : X) (closed : IsClosed ({x} : Set X))
    (base : ∀ a : Γ(A,⊤), x ∉ Stacks.Ample.nonvanishingLocus A a)
    (rank : letI : Algebra k (X.presheaf.stalk x) := (baseGerm s x).toAlgebra
            2 ≤ Module.finrank k (LinearMap.range (globalPairJetLinear s A x (pairFrameAt A x)))) :
    ∃ η : X, η ⤳ x ∧ topologicalKrullDim (closure ({η} : Set X)) = 1 ∧
      ∀ w : Γ(A,⊤), η ∉ Stacks.Ample.nonvanishingLocus A w := by
  classical
  letI : Algebra k (X.presheaf.stalk x) := (baseGerm s x).toAlgebra
  let f := globalPairJetLinear s A x (pairFrameAt A x)
  obtain ⟨b,ind⟩ := exists_linearIndependent_of_le_finrank (R := k) (M := LinearMap.range f)
    (show 2 ≤ Module.finrank k (LinearMap.range f) from rank)
  choose z hz using (fun n => (b n).property)
  have lin : LinearIndependent k (fun n : Fin 2 => f (z n)) := by
    have eq : (fun n : Fin 2 => f (z n)) = (LinearMap.range f).subtype ∘ b := funext hz
    exact eq ▸ ind.map_injOn (LinearMap.range f).subtype Subtype.val_injective.injOn
  let v : Fin 3 → Γ(A,⊤) := ![z 0,z 1,0]
  let p : Fin 2 → k := fun _ => 0
  apply primitiveBasePoint_exists_baseCurve_of_pairJets s d A anti ample gen x closed base v p
  change originalTripleJet A v x 0 - (0 : k) • originalTripleJet A v x 2 ≠ 0 ∧
    originalTripleJet A v x 1 - (0 : k) • originalTripleJet A v x 2 ∉
      k ∙ (originalTripleJet A v x 0 - (0 : k) • originalTripleJet A v x 2)
  simp only [zero_smul, sub_zero]
  change f (z 0) ≠ 0 ∧ f (z 1) ∉ k ∙ f (z 0)
  refine ⟨lin.ne_zero 0, ?_⟩
  simpa only [Set.image_singleton] using lin.notMem_span_image
    (s := ({0} : Set (Fin 2))) (x := 1) (by decide)

/-- If all points of the complete base locus are closed, the first jets of its sections
span at most one dimension at each base point. -/
theorem primitiveBasePoint_jetRank_le_one_of_closedBase {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (d : topologicalKrullDim X = 3) (A : X.Modules) [inv : Stacks.Ample.IsInvertibleModule X A]
    (anti : A ≅ sheafDual (canonicalBundle s)) (ample : Scheme.Modules.IsAmple X A)
    (gen : Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass A inv)))
    (allClosed : ∀ y : X, (∀ a : Γ(A,⊤), y ∉ Stacks.Ample.nonvanishingLocus A a) → IsClosed ({y} : Set X))
    (x : X) (base : ∀ a : Γ(A,⊤), x ∉ Stacks.Ample.nonvanishingLocus A a) :
    letI : Algebra k (X.presheaf.stalk x) := (baseGerm s x).toAlgebra
    Module.finrank k (LinearMap.range (globalPairJetLinear s A x (pairFrameAt A x))) ≤ 1 := by
  classical
  letI : Algebra k (X.presheaf.stalk x) := (baseGerm s x).toAlgebra
  by_contra! high
  obtain ⟨η,_,dimη,fixed⟩ := primitiveBasePoint_exists_baseCurve_of_jetRank s d A anti ample gen
    x (allClosed x base) base (show 2 ≤ Module.finrank k _ by omega)
  rw [(allClosed η fixed).closure_eq] at dimη
  have zero : topologicalKrullDim (({η} : Set X)) = 0 := topologicalKrullDim_eq_zero_of_subsingleton
  exact zero_ne_one (zero.symm.trans dimη)

end FanoThreefolds.PanelE
end

section
open AlgebraicGeometry CategoryTheory
open Stacks.ImmersionEvaluationSurjective (baseGerm)

universe u

namespace FanoThreefolds.PanelE

/-- At a closed point of a smooth prime Fano threefold the anticanonical system
has a nonvanishing section or its original first jets span at most two dimensions.
Integral Picard generation is derived from the numerical rank and exact index. -/
theorem anticanonical_nonvanishing_or_firstJetRank_le_two
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (d : topologicalKrullDim X = 3) :
    let A := sheafDual (canonicalBundle s)
    letI invA : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s d
    let cls := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 invA
    Scheme.Modules.IsAmple X A → MMP.Mori.picardNumber s = 1 →
    IsGreatest {r : ℤ | 0 < r ∧ ∃ c : X.picardGroup, X.picardClass A cls = r • c} 1 →
    ∀ x : X, IsClosed ({x} : Set X) →
      letI : Algebra k (X.presheaf.stalk x) := (baseGerm s x).toAlgebra
      (∃ t : Γ(A,⊤), x ∈ Stacks.Ample.nonvanishingLocus A t) ∨
        Module.finrank k (LinearMap.range (globalPairJetLinear s A x (pairFrameAt A x))) ≤ 2 := by
  classical
  let A := sheafDual (canonicalBundle s)
  letI : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s d
  refine fun ample rho index x closed => ?_
  by_cases live : ∃ t : Γ(A,⊤), x ∈ Stacks.Ample.nonvanishingLocus A t
  · exact Or.inl live
  · exact Or.inr (primitiveBasePoint_jetRank_le_two s d A (Iso.refl A) ample
      (indexOneAnticanonicalGenerator s d ample rho index) x closed
      (fun t h => live ⟨t,h⟩))

end FanoThreefolds.PanelE
end
