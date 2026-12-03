import FanoThreefolds.PanelEGenus
import FanoThreefolds.GenerationSectionCurves
import Lean.Meta.Basic
import FanoThreefolds.PanelEAnticanonicalSectionCurve
import Mathlib.LinearAlgebra.Dual.Lemmas

section
open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite Stacks.Duality
open Stacks.Ample (tensorPowModule tensorPowModuleZeroIso tensorPowModuleOneIso tensorPowModuleAddIso)

universe u
namespace FanoThreefolds.PanelE

attribute [local instance] recognitionDivisorInvertible ModuleCat.hasDerivedCategory
  _root_.SheafOfModules.hasDerivedCategory AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[instance_reducible] noncomputable local instance panelENormalizedAdjunctionMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

-- GenerationSectionCurves is a legacy module. Name resolution under `import all`
-- applies only to a module-system source. This local notation constructs the one
-- kernel constant already verified at GenerationSectionCurves.lean:281. The body
-- of the theorem below is checked with that constant at its original type.
local elab "cachedNormalizedPolarizationCut%" : term =>
  Lean.Meta.mkConstWithFreshMVarLevels (Lean.mkPrivateNameCore
    `FanoThreefolds.GenerationSectionCurves `FanoThreefolds.normalizedCutPolarization)

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem properCutProjection {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f]
    (D : X.IdealSheafData) : IsProper (D.subschemeι ≫ f) := by
  letI : IsClosedImmersion D.subschemeι := IsClosedImmersion.instSubschemeι D
  letI : IsProper D.subschemeι := inferInstance
  exact MorphismProperty.comp_mem (@IsProper) _ _ inferInstance inferInstance

theorem properPairCutProjection {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f]
    (D : X.IdealSheafData) (J : D.subscheme.IdealSheafData) : IsProper (J.subschemeι ≫ D.subschemeι ≫ f) :=
  @properCutProjection _ _ (D.subschemeι ≫ f) (properCutProjection f D) J

private theorem quasiSeparatedProper {X S : Scheme.{u}} (f : X ⟶ S) [h : IsProper f] :
    QuasiSeparated f := @AlgebraicGeometry.IsSeparated.instQuasiSeparated _ _ f h.toIsSeparated

/-- The normalized dualizing sheaf of a two-section anticanonical complete
intersection is the restriction of the anticanonical line bundle, including on
singular, reducible or nonreduced scheme-theoretic intersections. -/
theorem anticanonicalPairDualizing {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [v : IsProjectiveVariety k s] [Smooth s] (dim : topologicalKrullDim X = 3)
    (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H] (anti : H ≅ sheafDual (canonicalBundle s))
    (t : H.sections) (reg : IsRegularSection _ _ t) :
    let D := zeroScheme X H (t.eval (op ⊤))
    let G := (Scheme.Modules.pullback D.subschemeι).obj H
    letI := isInvertible_pullbackObj D.subschemeι H
    ∀ z : G.sections, IsRegularSection _ _ z →
      let j := (zeroScheme D.subscheme G (z.eval (op ⊤))).subschemeι
      Nonempty (dualizingSheafOverField (j ≫ D.subschemeι ≫ s) ≅ (Scheme.Modules.pullback j).obj G) := by
  intro D G z hz j
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj D.subschemeι H
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
  letI : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated s
  letI : IsClosedImmersion D.subschemeι := IsClosedImmersion.instSubschemeι D
  letI : IsProper (D.subschemeι ≫ s) := properCutProjection s D
  letI : QuasiSeparated (D.subschemeι ≫ s) := @quasiSeparatedProper _ _ _ (properCutProjection s D)
  letI : MMP.Mori.IsVariety k s := v.toIsVariety
  letI : SmoothOfRelativeDimension 3 s := MMP.Intersection.smoothOfRelativeDimension_of_isVariety s 3 dim
  let w := canonicalBundle s
  let inverse : w ≅ tensorPowModule X H (-1) :=
    (ρ_ w).symm ≪≫ whiskerLeftIso w (tensorPowModuleZeroIso X H).symm ≪≫
      (anticanonicalPowerCanonicalShift s dim H anti 0).some
  let ambient : (dualizingComplexOverField s).obj ≅
      (DerivedCategory.singleFunctor X.Modules (-3)).obj (tensorPowModule X H (-1)) :=
    (nonempty_relativeDualizingComplex_iso_and_relativeDualizingModule_iso_of_smooth s 3).1.some ≪≫
    (DerivedCategory.singleFunctor X.Modules (-3)).mapIso inverse
  let surface := cachedNormalizedPolarizationCut% s H t reg 3 (-1) ambient
  let surface' : (dualizingComplexOverField (D.subschemeι ≫ s)).obj ≅
      (DerivedCategory.singleFunctor D.subscheme.Modules (-2)).obj (tensorPowModule D.subscheme G 0) :=
    by simpa only [D,G,show (1:ℤ)-3 = -2 by decide,show (1:ℤ) + -1 = 0 by decide] using surface
  let curve := cachedNormalizedPolarizationCut% (D.subschemeι ≫ s) G z hz 2 0 surface'
  let L := (Scheme.Modules.pullback j).obj G
  letI : Stacks.Ample.IsInvertibleModule _ L := isInvertible_pullbackObj j G
  exact ⟨(DerivedCategory.homologyFunctor _ (-1)).mapIso curve ≪≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso _ (-1)).app _ ≪≫ tensorPowModuleOneIso _ L⟩

end FanoThreefolds.PanelE
end

section
open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite

universe u
namespace FanoThreefolds.PanelE

attribute [local instance] recognitionDivisorInvertible

@[instance_reducible] noncomputable local instance panelEPointObstructionMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Every module map from the defining ideal to the structure sheaf extends across
the natural inclusion into the structure sheaf. -/
def IdealMapsExtend {C : Scheme.{u}} (Z : C.IdealSheafData) : Prop :=
  ∀ f : Stacks.ClosedImmersion.idealSheaf Z.subschemeι.toLRSHom.toShHom ⟶
      SheafOfModules.unit C.ringCatSheaf,
    ∃ a : SheafOfModules.unit C.ringCatSheaf ⟶ SheafOfModules.unit C.ringCatSheaf,
      Stacks.IdealSheafSequence.divisorIdealMap Z ≫ a = f

/-- When the polarization is the dualizing sheaf, the extension property of an
ideal bounds the first cohomology of the twisted ideal by that of the polarization. -/
theorem dualizingIdeal_h1_le_one_of_mapsExtend (S : CohenMacaulayCurveSituation.{u})
    (L : S.X.Modules) [invL : Stacks.Ample.IsInvertibleModule S.X L]
    (canonical : L ≅ Stacks.Duality.dualizingSheafOverField S.f)
    (h1 : Module.finrank S.k (cohomologyOverField S.k S.f L 1) = 1)
    (Z : S.X.IdealSheafData) (extend : IdealMapsExtend Z) :
    Module.finrank S.k (cohomologyOverField S.k S.f (S.idealTwist Z L) 1) ≤ 1 := by
  letI := Scheme.Modules.linearOverBase S.f
  letI : Functor.Linear S.k (globalSectionsOver S.f) := globalSectionsOver_linear_linearOverBase S.f
  letI : L.IsCoherent := SheafOfModules.isCoherent_of_isInvertible S.k S.f L
  letI : (S.idealTwist Z L).IsCoherent := fixedTest_idealTwistCoherent S L Z
  let T := Scheme.Modules.tensorLeft L
  let O := SheafOfModules.unit S.X.ringCatSheaf
  let I := S.idealSheafModule Z
  let i : I ⟶ O := Stacks.IdealSheafSequence.divisorIdealMap Z
  let ω := Stacks.Duality.dualizingSheafOverField S.f
  letI : T.IsEquivalence :=
    (Stacks.SheafOfModules.isInvertible_iff_tensorLeftFunctor_isEquivalence _ _ L).mp
      (Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ invL)
  let e : T.obj O ≅ L := ρ_ L
  let d : T.obj O ≅ ω := e ≪≫ canonical
  let restriction := Linear.leftComp S.k ω (T.map i)
  have onto : Function.Surjective restriction := by
    intro g
    let f := T.preimage (g ≫ d.inv)
    obtain ⟨a,ha⟩ := extend f
    refine ⟨T.map a ≫ d.hom, ?_⟩
    change T.map i ≫ T.map a ≫ d.hom = g
    rw [← Category.assoc, ← T.map_comp, ha, T.map_preimage, Category.assoc,
      d.inv_hom_id, Category.comp_id]
  have rank : Module.finrank S.k (T.obj O ⟶ ω) = 1 :=
    (Linear.homCongr S.k e (Iso.refl ω)).finrank_eq.trans
      ((finrank_hom_dualizingSheafOverField_eq_finrank_cohomologyOverField_one S.f
        S.dimension_one.le L (isQuasicoherent_of_isCoherent L)).trans h1)
  letI : Module.Finite S.k (T.obj O ⟶ ω) := Module.finite_of_finrank_pos (rank.symm ▸ Nat.zero_lt_one)
  have le := LinearMap.finrank_le_finrank_of_surjective (f := restriction) onto
  change Module.finrank S.k (S.idealTwist Z L ⟶ ω) ≤ Module.finrank S.k (T.obj O ⟶ ω) at le
  exact (finrank_hom_dualizingSheafOverField_eq_finrank_cohomologyOverField_one S.f
    S.dimension_one.le (S.idealTwist Z L) (isQuasicoherent_of_isCoherent _)).symm.le.trans
    (le.trans rank.le)

/-- The closed point ideal extension test suffices for the generation of
an invertible dualizing sheaf on a proper curve with scalar constants. -/
theorem dualizingCurve_generates_of_pointIdealMapsExtend
    {k : Type u} [Field k] [IsAlgClosed k] {C : Scheme.{u}} (q : C ⟶ Spec (.of k))
    [IsProper q] [IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ q.appTop)]
    (dimC : topologicalKrullDim C = 1) (L : C.Modules) [Stacks.Ample.IsInvertibleModule C L]
    (canonical : L ≅ Stacks.Duality.dualizingSheafOverField q)
    (h1 : Module.finrank k (cohomologyOverField k q L 1) = 1)
    (extend : ∀ (x : C) (hx : IsClosed ({x} : Set C)), IdealMapsExtend (pointOfClosedPoint q x hx).ker) :
    Stacks.ProjectiveFromSections.GeneratesStalks (id : Γ(L, ⊤) → Γ(L, ⊤)) := by
  classical
  let S : CohenMacaulayCurveSituation := {k := k, X := C, f := q, dimension_one := dimC}
  apply generatesStalks_of_forall_isClosed_exists_mem_nonvanishingLocus q L id
  intro x hx
  let p : Spec (.of k) ⟶ C := pointOfClosedPoint q x hx
  have tri : p ≫ q = 𝟙 _ := pointOfClosedPoint_comp q x hx
  letI : IsClosedImmersion p := isClosedImmersion_of_comp_eq_id q p tri
  have len : IsZeroDimensionalOfDegree (p ≫ q) 1 := by
    rw [tri]
    exact ⟨topologicalKrullDim_zero_of_discreteTopology _, finrank_globalSections_eq_one k (𝟙 _)⟩
  have dZ := (S.subschemeDegree_ker_eq_of_isZeroDimensionalOfDegree p len).1
  have sur := anticanonicalCurve_restrictionSections_onto S L p.ker dZ
    (dualizingIdeal_h1_le_one_of_mapsExtend S L canonical h1 p.ker (extend x hx)) h1
  have onto : Function.Surjective (pullbackSectionTop p L) := by
    rw [← Scheme.Hom.toImage_imageι p]
    exact surjective_pullbackSectionTop_comp_of_isIso _ _ L
      (S.surjective_pullbackSectionTop_subschemeι p.ker L sur)
  let N := (Scheme.Modules.pullback p).obj L
  letI : Stacks.Ample.IsInvertibleModule (Spec (.of k)) N := isInvertible_pullbackObj p L
  let y := IsLocalRing.closedPoint k
  obtain ⟨b,hb⟩ := exists_mem_nonvanishingLocus_of_subsingleton N y
  obtain ⟨a,ha⟩ := onto b
  have here : y ∈ Stacks.Ample.nonvanishingLocus N (pullbackSectionTop p L a) := by rw [ha]; exact hb
  have h := (Stacks.NonvanishingPullback.mem_nonvanishingLocus_pullback_iff p L a y).mp here
  refine ⟨a, ?_⟩
  change p y ∈ Stacks.Ample.nonvanishingLocus L a at h
  simpa only [p, pointOfClosedPoint_apply, id_eq] using h

/-- If the anticanonical system has a base point, every regular section curve of
dimension one has a closed point with a map from its actual ideal to its
structure sheaf that does not extend to an endomorphism of the structure sheaf. -/
theorem anticanonicalPair_has_nonextendingPointIdeal {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dimX : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (anti : H ≅ sheafDual (canonicalBundle s)) (ample : Scheme.Modules.IsAmple X H)
    (base : ¬ Stacks.ProjectiveFromSections.GeneratesStalks (id : Γ(H, ⊤) → Γ(H, ⊤)))
    (t : H.sections) (reg : IsRegularSection _ _ t) :
    let D := zeroScheme X H (t.eval (op ⊤))
    let G := (Scheme.Modules.pullback D.subschemeι).obj H
    letI := isInvertible_pullbackObj D.subschemeι H
    ∀ z : G.sections, IsRegularSection _ _ z →
      let C := zeroScheme D.subscheme G (z.eval (op ⊤))
      let q := C.subschemeι ≫ D.subschemeι ≫ s
      letI : LocallyOfFiniteType q := @IsProper.toLocallyOfFiniteType _ _ q (properPairCutProjection s D C)
      topologicalKrullDim C.subscheme = 1 →
      ∃ (x : C.subscheme) (hx : IsClosed ({x} : Set C.subscheme)),
        ¬ IdealMapsExtend (pointOfClosedPoint q x hx).ker := by
  classical
  intro D G
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj D.subschemeι H
  intro z hz C q dimC
  let L := (Scheme.Modules.pullback C.subschemeι).obj G
  letI : IsProper q := properPairCutProjection s D C
  letI : Stacks.Ample.IsInvertibleModule C.subscheme L := isInvertible_pullbackObj C.subschemeι G
  letI := fixedConstants_iso q (anticanonicalSectionCurveRanks s dimX H anti ample t reg z hz).1
  obtain ⟨canonical⟩ := anticanonicalPairDualizing s dimX H anti t reg z hz
  obtain ⟨_,_,_,h1⟩ := anticanonicalSectionCurveNumerics s dimX H anti ample t reg z hz dimC
  by_contra! extension
  apply base
  exact anticanonicalGeneration_of_sectionCurve s dimX H anti ample t reg z hz
    (dualizingCurve_generates_of_pointIdealMapsExtend q dimC L canonical.symm h1 extension)

end FanoThreefolds.PanelE
end

section
open AlgebraicGeometry CategoryTheory Opposite

universe u
namespace FanoThreefolds.PanelE

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem restriction_onto_iff_h1_injective (S : CohenMacaulayCurveSituation.{u})
    (L : S.X.Modules) [Stacks.Ample.IsInvertibleModule S.X L] (Z : S.X.IdealSheafData) :
    Function.Surjective ((S.subschemeRestrictionπ Z L).val.app (op ⊤)) ↔
      Function.Injective (cohomologyOverFieldMap S.k S.f (S.idealTwistι Z L) 1).hom := by
  let p := S.subschemeRestrictionπ Z L
  let h := (cohomologyOverFieldMap S.k S.f p 0).hom
  let a := (cohomologyOverFieldMap S.k S.f (S.idealTwistι Z L) 1).hom
  have sections : Function.Surjective (p.val.app (op ⊤)) ↔ Function.Surjective h := by
    constructor
    · intro onto y
      obtain ⟨x,hx⟩ := onto (cohomologyOverFieldZeroEquivSections S.k S.f _ y)
      let v := (cohomologyOverFieldZeroEquivSections S.k S.f L).symm x
      refine ⟨v,(cohomologyOverFieldZeroEquivSections S.k S.f _).injective ?_⟩
      change cohomologyOverFieldZeroEquivSections S.k S.f _ ((cohomologyOverFieldMap S.k S.f p 0).hom v) = _
      rw [cohomologyOverFieldZeroEquivSections_cohomologyOverFieldMap]
      have forget : p.app ⊤ x = (p.val.app (op ⊤)) x := rfl
      exact (congrArg (p.app ⊤) ((cohomologyOverFieldZeroEquivSections S.k S.f L).apply_symm_apply x)).trans
        (forget.trans hx)
    · intro onto y
      obtain ⟨v,hv⟩ := onto ((cohomologyOverFieldZeroEquivSections S.k S.f _).symm y)
      refine ⟨cohomologyOverFieldZeroEquivSections S.k S.f L v, ?_⟩
      have eq := cohomologyOverFieldZeroEquivSections_cohomologyOverFieldMap S.k S.f p v
      change h v = _ at hv
      change cohomologyOverFieldZeroEquivSections S.k S.f _ (h v) = _ at eq
      rw [hv] at eq
      exact eq.symm.trans (Equiv.apply_symm_apply _ _)
  refine sections.trans ?_
  obtain ⟨δ, _, _, exactAtTarget, exactAtSource⟩ := exists_cohomologyOverField_longExactSequence
    S.k S.f (S.shortExact_idealTwistι_subschemeRestrictionπ Z L)
  constructor
  · intro onto x y same
    apply sub_eq_zero.mp
    obtain ⟨v,hv⟩ := (exactAtSource 0 (x-y)).mp
      (show a (x-y) = 0 by rw [map_sub,same,sub_self])
    exact hv.symm.trans ((exactAtTarget 0 v).mpr (onto v))
  · intro inj v
    apply (exactAtTarget 0 v).mp
    apply inj
    exact ((exactAtSource 0 ((δ 0).hom v)).mpr ⟨v,rfl⟩).trans (map_zero a).symm

private theorem h1_injective_iff_dualizingExtension (S : CohenMacaulayCurveSituation.{u})
    {E L : S.X.Modules} (i : E ⟶ L) (hE : E.IsQuasicoherent) (hL : L.IsQuasicoherent) :
    Function.Injective (cohomologyOverFieldMap S.k S.f i 1).hom ↔
      Function.Surjective (fun b : L ⟶ Stacks.Duality.dualizingSheafOverField S.f => i ≫ b) := by
  let a := (cohomologyOverFieldMap S.k S.f i 1).hom
  let DE := Stacks.Duality.clauseFiveAddEquiv S.f S.dimension_one.le E hE
  let DL := Stacks.Duality.clauseFiveAddEquiv S.f S.dimension_one.le L hL
  have nat (b : L ⟶ Stacks.Duality.dualizingSheafOverField S.f) :
      DE (i ≫ b) = a.dualMap (DL b) :=
    Stacks.Duality.clauseFiveAddEquiv_naturality S.f S.dimension_one.le E L hE hL i b
  constructor
  · intro inj g
    obtain ⟨v,hv⟩ := (LinearMap.dualMap_surjective_of_injective (f := a) inj) (DE g)
    obtain ⟨b,hb⟩ := DL.surjective v
    exact ⟨b,DE.injective ((nat b).trans ((congrArg a.dualMap hb).trans hv))⟩
  · intro onto
    apply (LinearMap.dualMap_surjective_iff (f := a)).mp
    intro v
    obtain ⟨g,hg⟩ := DE.surjective v
    obtain ⟨b,hb⟩ := onto g
    exact ⟨DL b,(nat b).symm.trans ((congrArg DE hb).trans hg)⟩

/-- Restriction of the complete canonical series to an arbitrary closed
subscheme is onto exactly when every map from its ideal to the structure
sheaf extends. Both the curve and its test may be reducible or nonreduced. -/
theorem canonicalRestriction_iff_idealMapsExtend (S : CohenMacaulayCurveSituation.{u})
    (L : S.X.Modules) [invL : Stacks.Ample.IsInvertibleModule S.X L]
    (canonical : L ≅ Stacks.Duality.dualizingSheafOverField S.f) (Z : S.X.IdealSheafData) :
    Function.Surjective ((S.subschemeRestrictionπ Z L).val.app (op ⊤)) ↔ IdealMapsExtend Z := by
  letI : L.IsCoherent := SheafOfModules.isCoherent_of_isInvertible S.k S.f L
  letI : (S.idealTwist Z L).IsCoherent := fixedTest_idealTwistCoherent S L Z
  refine (restriction_onto_iff_h1_injective S L Z).trans
    ((h1_injective_iff_dualizingExtension S (S.idealTwistι Z L)
      (isQuasicoherent_of_isCoherent _) (isQuasicoherent_of_isCoherent _)).trans ?_)
  let T := Scheme.Modules.tensorLeft L
  let ω := Stacks.Duality.dualizingSheafOverField S.f
  let O := SheafOfModules.unit S.X.ringCatSheaf
  let I := S.idealSheafModule Z
  let i : I ⟶ O := Stacks.IdealSheafSequence.divisorIdealMap Z
  let e : T.obj O ≅ L := SheafOfModules.tensorSheafUnitRightIso S.X.toRingedSpace L
  let d : T.obj O ≅ ω := e ≪≫ canonical
  letI : T.IsEquivalence :=
    (Stacks.SheafOfModules.isInvertible_iff_tensorLeftFunctor_isEquivalence _ _ L).mp
      (Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ invL)
  constructor
  · intro onto f
    obtain ⟨b,hb⟩ := onto (T.map f ≫ d.hom)
    change (T.map i ≫ e.hom) ≫ b = T.map f ≫ d.hom at hb
    refine ⟨T.preimage (e.hom ≫ b ≫ d.inv), T.map_injective ?_⟩
    change T.map (i ≫ T.preimage (e.hom ≫ b ≫ d.inv)) = T.map f
    rw [T.map_comp,T.map_preimage]
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using
      congrArg (fun v : T.obj I ⟶ ω => v ≫ d.inv) hb
  · intro extend g
    obtain ⟨a,ha⟩ := extend (T.preimage (g ≫ d.inv))
    refine ⟨e.inv ≫ T.map a ≫ d.hom, ?_⟩
    change (T.map i ≫ e.hom) ≫ e.inv ≫ T.map a ≫ d.hom = g
    rw [Category.assoc, e.hom_inv_id_assoc, ← Category.assoc, ← T.map_comp, ha,
      T.map_preimage, Category.assoc, d.inv_hom_id, Category.comp_id]

attribute [local instance] recognitionDivisorInvertible

/-- On every regular anticanonical section curve of dimension one, at every
closed subscheme, the actual restriction test is the ideal extension test. -/
theorem anticanonicalPair_restriction_iff_idealMapsExtend
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s] (dimX : topologicalKrullDim X = 3)
    (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H] (anti : H ≅ sheafDual (canonicalBundle s))
    (ample : Scheme.Modules.IsAmple X H) (t : H.sections) (reg : IsRegularSection _ _ t) :
    let D := zeroScheme X H (t.eval (op ⊤))
    let G := (Scheme.Modules.pullback D.subschemeι).obj H
    letI := isInvertible_pullbackObj D.subschemeι H
    ∀ (z : G.sections) (hz : IsRegularSection _ _ z),
      let C := zeroScheme D.subscheme G (z.eval (op ⊤))
      let q := C.subschemeι ≫ D.subschemeι ≫ s
      let L := (Scheme.Modules.pullback C.subschemeι).obj G
      ∀ dimC : topologicalKrullDim C.subscheme = 1,
        letI : IsProper q := properPairCutProjection s D C
        letI := fixedConstants_iso q (anticanonicalSectionCurveRanks s dimX H anti ample t reg z hz).1
        let S : CohenMacaulayCurveSituation := {k := k, X := C.subscheme, f := q, dimension_one := dimC}
        ∀ Z : C.subscheme.IdealSheafData,
          Function.Surjective ((S.subschemeRestrictionπ Z L).val.app (op ⊤)) ↔ IdealMapsExtend Z := by
  intro D G
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj D.subschemeι H
  intro z hz C q L dimC
  letI : IsProper q := properPairCutProjection s D C
  letI : Stacks.Ample.IsInvertibleModule C.subscheme L := isInvertible_pullbackObj C.subschemeι G
  letI := fixedConstants_iso q (anticanonicalSectionCurveRanks s dimX H anti ample t reg z hz).1
  let S : CohenMacaulayCurveSituation := {k := k, X := C.subscheme, f := q, dimension_one := dimC}
  change ∀ Z : C.subscheme.IdealSheafData,
    Function.Surjective ((S.subschemeRestrictionπ Z L).val.app (op ⊤)) ↔ IdealMapsExtend Z
  intro Z
  obtain ⟨d⟩ := anticanonicalPairDualizing s dimX H anti t reg z hz
  exact canonicalRestriction_iff_idealMapsExtend S L d.symm Z

end FanoThreefolds.PanelE
end
