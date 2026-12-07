import FanoThreefolds.RecognitionTwists
import FanoThreefolds.GenerationMembers
import StacksFrontier.AlgebraicGeometry.Variety.EulerChar.BaseFieldInvariance
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.PicardForm
import StacksFrontier.AlgebraicGeometry.DeRham.Complex.BaseChange
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.DualSectionsInfinitesimal
import StacksFrontier.AlgebraicGeometry.InvertibleRankOneScheme.Basic
import StacksFrontier.AlgebraicGeometry.Reflexive.DualMap
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.IrreducibleSeparablyClosed
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.Reduced
import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.BaseChange
import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.BaseChange
import FanoThreefolds.PanelBPrimitiveSurfaceDegree
import DelPezzo.CubicLinesPicardClasses
import DelPezzo.BlowupCriterionSquare
import DelPezzo.OrdinaryDescent
import FanoThreefolds.PanelBPencilChart
import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniFamilyDivisors
import FanoThreefolds.PanelBPencilPicard
import DelPezzo.CastelnuovoSurfaceRefinement
import DelPezzo.CastelnuovoPencilFlatLocus

section
open AlgebraicGeometry CategoryTheory MonoidalCategory TopologicalSpace
open Stacks.Ample (tensorPowModule tensorPowModuleOneIso tensorPowModuleZeroIso tensorPowModuleAddIso)

universe u

namespace FanoThreefolds.PanelB.DegreeBound

attribute [local instance] recognitionDivisorInvertible FanoThreefolds.recognitionTwistsMonoidal

/-- The integral triple intersection of an actual polarization is unchanged by
arbitrary extension of the ground field. This uses the Euler characteristics of
the four actual pullback sheaves computing the third difference. -/
theorem cube_field_extension {k K : Type u} [Field k] [Field K] [Algebra k K]
    {X Y : Scheme.{u}} (q : Y ⟶ X) (r : Y ⟶ Spec (.of K)) (s : X ⟶ Spec (.of k))
    (cart : IsPullback q r s (specMapAlgebraMap k K)) [IsProper s] [IsProper r]
    (dx : topologicalKrullDim X ≤ (3 : ℕ)) (dy : topologicalKrullDim Y ≤ (3 : ℕ))
    (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H] :
    selfIntersectionNumber K r (𝟙 Y) 3 dy ((Scheme.Modules.pullback q).obj H) =
      selfIntersectionNumber k s (𝟙 X) 3 dx H := by
  let P := tensorPowModule X H
  let B := Scheme.Modules.pullback q
  let T : ℤ → Y.Modules := fun n => B.obj (P n)
  letI (n : ℤ) : Stacks.Ample.IsInvertibleModule X (P n) :=
    Stacks.Ample.isInvertibleModule_tensorPowModule X H n
  letI (n : ℤ) : (P n).IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k s _
  letI (n : ℤ) : (T n).IsCoherent :=
    isCoherent_pullback_of_isPullback_specMapAlgebraMap k K q r s cart (P n)
  letI : Stacks.Ample.IsInvertibleModule Y (T 1) := isInvertible_pullbackObj q (P 1)
  letI : Stacks.Ample.IsInvertibleModule Y (B.obj H) := isInvertible_pullbackObj q H
  let one : P 1 ≅ H := tensorPowModuleOneIso X H
  have eqX : selfIntersectionNumber k s (𝟙 X) 3 dx (P 1) =
      selfIntersectionNumber k s (𝟙 X) 3 dx H :=
    intersectionNumber_eq_of_forall_iso k s (𝟙 X) 3 dx _ _ (fun _ => ⟨one⟩)
  have eqY : selfIntersectionNumber K r (𝟙 Y) 3 dy (B.obj H) =
      selfIntersectionNumber K r (𝟙 Y) 3 dy (T 1) :=
    intersectionNumber_eq_of_forall_iso K r (𝟙 Y) 3 dy _ _ (fun _ => ⟨B.mapIso one.symm⟩)
  have χ (n : ℤ) : eulerCharacteristic K r (T n) = eulerCharacteristic k s (P n) :=
    (eulerCharacteristic_baseChange_field k K q r s cart (P n)).symm
  rw [eqY,← eqX,selfIntersectionCube_eq_euler r dy T
    (B.mapIso (tensorPowModuleZeroIso X H) ≪≫ pullbackObjUnitIsoUnit q)
    (fun n => (Stacks.Tag01VSPullbackTensor.schemePullbackTensorIso q (P n) (P 1)).symm ≪≫
      B.mapIso (tensorPowModuleAddIso X H n 1)),
    selfIntersectionCube_eq_euler s dx P (tensorPowModuleZeroIso X H)
      (fun n => tensorPowModuleAddIso X H n 1),χ,χ,χ,χ]

end FanoThreefolds.PanelB.DegreeBound
end

section
open AlgebraicGeometry CategoryTheory MonoidalCategory TopologicalSpace

universe u

namespace FanoThreefolds.PanelB.DegreeBound

attribute [local instance] recognitionDivisorInvertible FanoThreefolds.recognitionTwistsMonoidal

/-- The smooth index-two polarized threefold, including its actual cube and
intrinsic canonical square-root isomorphism, commutes with a field extension. -/
theorem polarized_threefold_field_extension {k K : Type u} [Field k] [IsAlgClosed k]
    [Field K] [Algebra k K] {X Y : Scheme.{u}} (q : Y ⟶ X)
    (r : Y ⟶ Spec (.of K)) (s : X ⟶ Spec (.of k)) [hx : IsProjectiveVariety k s]
    [Smooth s] (pb : IsPullback q r s (specMapAlgebraMap k K))
    (dx : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (amp : Scheme.Modules.IsAmple X H) (square : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H)) :
    let T := (Scheme.Modules.pullback q).obj H
    ∃ (hy : IsProjectiveVariety K r) (dy : topologicalKrullDim Y = 3),
      Smooth r ∧ Scheme.Modules.IsAmple Y T ∧ Nonempty (sheafDual (canonicalBundle r) ≅ T ⊗ T) ∧
      (letI := isProper_of_isProjectiveMorphism r hy.isProjective
       selfIntersectionNumber K r (𝟙 Y) 3 dy.le T = selfIntersectionNumber k s (𝟙 X) 3 dx.le H) := by
  classical
  let B := Scheme.Modules.pullback q
  let T := B.obj H
  let W := canonicalBundle s
  letI : IsVariety k s := hx.toIsVariety
  letI : IsIntegral X := hx.toIsVariety.toIsIntegral
  letI : GeometricallyIrreducible s := geometricallyIrreducible_of_irreducibleSpace_of_isSepClosed k X s
  letI : GeometricallyReduced s := geometricallyReduced_of_isReduced s
  letI : IsIntegral Y := (GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible s).1
    (specMapAlgebraMap k K) _ _ pb
  letI : IsProper r := isProper_of_isPullback_specMapAlgebraMap k K q r s pb
  letI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace r
  letI : Smooth r := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Smooth) pb inferInstance
  letI : IsVariety K r := ⟨⟩
  letI hy : IsProjectiveVariety K r := (isProjectiveVariety_iff_isProjective K r).2
    (IsProjective.of_isPullback pb.flip ((isProjectiveVariety_iff_isProjective k s).1 hx))
  have dy := (topologicalKrullDim_baseChange k K q r s pb).trans dx
  letI : IsAffineHom q := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @IsAffineHom) pb.flip inferInstance
  letI : MMP.Mori.IsVariety k s := hx.toIsVariety
  letI : SmoothOfRelativeDimension 3 s := MMP.Intersection.smoothOfRelativeDimension_of_isVariety s 3 dx
  letI : Stacks.Ample.IsInvertibleModule X W := Stacks.Discriminant.isInvertible_relativeDifferentialForms s 3
  letI : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank W 1 :=
    Stacks.InvertibleRankOneScheme.isFiniteLocallyFreeOfRank_one_of_isInvertibleModule X W
  let w := Scheme.Hom.relativeDifferentialFormsMap q s r (specMapAlgebraMap k K) pb.w 3
  letI : IsIso w := Scheme.Hom.isIso_relativeDifferentialFormsMap_of_isPullback q s r
    (specMapAlgebraMap k K) pb 3
  let forms : B.obj W ≅ canonicalBundle r := asIso w
  let dual : sheafDual (canonicalBundle r) ≅ B.obj (sheafDual W) :=
    Stacks.AlgebraicGeometry.ReflexiveModules.dualSheafIsoOfIso forms ≪≫
      (Stacks.FundamentalGroup.pullbackDualSheafIso q W
        (AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree W 1)).symm
  exact ⟨hy,dy,inferInstance,Scheme.Modules.isAmple_pullback_of_isAffineHom q H amp,
    ⟨dual ≪≫ B.mapIso square.some ≪≫ Stacks.Tag01VSPullbackTensor.schemePullbackTensorIso q H H⟩,
    cube_field_extension q r s pb dx.le dy.le H⟩

end FanoThreefolds.PanelB.DegreeBound
end

section
open AlgebraicGeometry CategoryTheory MonoidalCategory TopologicalSpace

universe u

namespace FanoThreefolds.PanelB.DegreeBound

attribute [local instance] recognitionDivisorInvertible FanoThreefolds.recognitionTwistsMonoidal

/-- An over-field isomorphism from a genuine smooth del Pezzo hyperplane model
transports its degree and the class of the pullback polarization simultaneously. -/
theorem unmarked_geometric_surface_transport {k : Type u} [Field k]
    {S T X : Scheme.{u}} (r : S ⟶ Spec (.of k)) (s : T ⟶ Spec (.of k))
    (p : S ⟶ X) (q : T ⟶ X) (e : S ≅ T)
    (base : e.hom ≫ s = r) (ambient : e.hom ≫ q = p)
    (H : X.Modules) [invH : Stacks.Ample.IsInvertibleModule X H] (d : ℤ)
    (surf : DelPezzo.IsSmoothProjectiveIntegralSurface r)
    (ample : DelPezzo.IntrinsicAnticanonicalAmple r) (square : DelPezzo.CanonicalSquareIs r d)
    (pol : (Scheme.Modules.pullback p).obj H ≅ DelPezzo.anticanonicalBundle r) :
    ∃ target : DelPezzo.IsSmoothProjectiveIntegralSurface s,
      DelPezzo.IntrinsicAnticanonicalAmple s ∧ DelPezzo.CanonicalSquareIs s d ∧
      Stacks.Picard.schemePullbackClassHom q (X.picardClass H invH) =
        -DelPezzo.CubicPicard.canonical s target := by
  classical
  have b : e.inv ≫ r = s := by rw [← base,Iso.inv_hom_id_assoc]
  have a : e.inv ≫ p = q := by rw [← ambient,Iso.inv_hom_id_assoc]
  have target : DelPezzo.IsSmoothProjectiveIntegralSurface s :=
    b ▸ DelPezzo.smoothProjectiveIntegralSurface_of_iso e.symm r surf
  have aT : DelPezzo.IntrinsicAnticanonicalAmple s := b ▸ DelPezzo.intrinsicAnticanonicalAmple_of_iso e.symm r surf ample
  refine ⟨target,aT,DelPezzo.BlowupCriterion.canonicalSquareIsoSurface s r target surf e.symm b square,?_⟩
  obtain ⟨wiS,_⟩ := ample
  obtain ⟨wiT,_⟩ := aT
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 (DelPezzo.canonicalBundle r) := wiS
  let W := DelPezzo.canonicalBundle s
  let G := (Scheme.Modules.pullback q).obj H
  letI wi : Stacks.SheafOfModules.IsInvertible T.presheaf T.ringCatSheaf.2 W :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 wiT
  letI gi : Stacks.SheafOfModules.IsInvertible T.presheaf T.ringCatSheaf.2 G :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 (isInvertible_pullbackObj q H)
  let newPol : G ≅ DelPezzo.anticanonicalBundle s :=
    (Scheme.Modules.pullbackCongr a.symm).app H ≪≫ ((Scheme.Modules.pullbackComp e.inv p).app H).symm ≪≫
      (Scheme.Modules.pullback e.inv).mapIso pol ≪≫ DelPezzo.anticanonicalBundle_isoPullback s r e.symm b
  let eval : sheafDual W ⊗ W ≅ 𝟙_ T.Modules :=
    @asIso _ _ _ _ (Stacks.SheafOfModules.evaluation T.presheaf T.ringCatSheaf.2 W)
      (Stacks.SheafOfModules.Invertible.isIso_evaluation T.presheaf T.ringCatSheaf.2 W)
  have pc := DelPezzo.CubicPicard.pullbackClass_of_iso q H G invH gi (Iso.refl _)
  have inverse : T.picardClass W wi = -(T.picardClass G gi) :=
    Stacks.SheafOfModules.picardClass_eq_neg_of_isTrivial_tensorSheaf T G W gi wi
      (Stacks.SheafOfModules.isInvertible_schemeTensor T G W gi wi) ⟨whiskerRightIso newPol W ≪≫ eval⟩
  exact pc.trans ((congrArg (fun x : T.picardGroup => -x) inverse).trans (neg_neg _)).symm

end FanoThreefolds.PanelB.DegreeBound
end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u
namespace FanoThreefolds.PanelB.DegreeBound
noncomputable section

private local instance invertiblePencilEquation {X : Scheme.{u}} (H : X.Modules)
    [line : Stacks.Ample.IsInvertibleModule X H] :
    SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 H := line

/-- For a parameter over any test scheme, the specialized pencil is the actual
zero scheme of the original two sections combined with its parameter coordinate.
The comparison commutes with projection both to the original variety and to the test scheme. -/
theorem markedPencil_member_equation {S X T Y : Scheme.{u}}
    (f : X ⟶ S) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H] (s t : Γ(H,⊤))
    (h : T ⟶ AffineSpace (ULift.{u} Unit) S)
    (g : Y ⟶ (DelPezzo.affinePencilIncidence H s t).subscheme) (q : Y ⟶ T)
    (sq : IsPullback g q ((DelPezzo.affinePencilIncidence H s t).subschemeι ≫
      AffineSpace.map (ULift.{u} Unit) f) h) :
    let fieldMap := h ≫ (AffineSpace (ULift.{u} Unit) S ↘ S)
    let X' := pullback f fieldMap
    let b := pullback.fst f fieldMap
    let o := pullback.snd f fieldMap
    let L := (Scheme.Modules.pullback b).obj H
    let scalar := o.appTop (h.appTop (AffineSpace.coord S (ULift.up ())))
    let w := pullbackGlobalSections b H s + scalar • pullbackGlobalSections b H t
    let D := zeroScheme X' L w
    let r := g ≫ (DelPezzo.affinePencilIncidence H s t).subschemeι ≫ (AffineSpace (ULift.{u} Unit) X ↘ X)
    ∃ e : D.subscheme ≅ Y, e.hom ≫ q = D.subschemeι ≫ o ∧ e.hom ≫ r = D.subschemeι ≫ b := by
  intro fieldMap X' b o L scalar w D r
  let N := ULift.{u} Unit
  let Z := DelPezzo.affinePencilIncidence H s t
  let am := AffineSpace.map N f
  let px := AffineSpace N X ↘ X
  let ps := AffineSpace N S ↘ S
  let ambient := AffineSpace.isPullback_map (n := N) f
  have field : b ≫ f = o ≫ h ≫ ps := pullback.condition
  obtain ⟨a,amap,aproj⟩ := ambient.exists_lift (o ≫ h) b (by simpa only [Category.assoc] using field.symm)
  have cart : IsPullback a o am h :=
    IsPullback.of_right (h₁₂ := px) (by rw [aproj]; exact IsPullback.of_hasPullback f fieldMap) amap ambient.flip
  let coeff : Fin 2 → Γ(AffineSpace N X,⊤) := ![1,AffineSpace.coord X (ULift.up ())]
  let values : Fin 2 → Γ(X',⊤) := ![1,scalar]
  have value (i : Fin 2) : a.appTop (coeff i) = values i := by
    fin_cases i
    · exact map_one a.appTop.hom
    · change a.appTop (AffineSpace.coord X (ULift.up ())) = scalar
      rw [← AffineSpace.map_appTop_coord (n := N) f (ULift.up ())]
      change (a ≫ am).appTop (AffineSpace.coord S (ULift.up ())) = _
      rw [amap]
      rfl
  have eqD : D = Z.comap a := by
    have eqn := Stacks.Bertini.zeroScheme_sum_smul_comap H px a b aproj coeff values value ![s,t]
    change zeroScheme X' L w = _
    simpa only [Z,DelPezzo.affinePencilIncidence,L,w,coeff,values,Fin.sum_univ_two,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,one_smul] using eqn
  have lifted : ∃ i : D.subscheme ⟶ Z.subscheme, IsPullback i D.subschemeι Z.subschemeι a := by
    rw [eqD]
    exact ⟨_,(Stacks.Bertini.isPullback_subschemeι_comap Z a).flip⟩
  obtain ⟨i,pb⟩ := lifted
  have cut := pb.paste_vert cart
  let e := cut.isoPullback ≪≫ sq.isoPullback.symm
  have eg : e.hom ≫ g = i := by
    dsimp only [e,Iso.trans_hom,Iso.symm_hom]
    rw [Category.assoc,sq.isoPullback_inv_fst,cut.isoPullback_hom_fst]
  have eq : e.hom ≫ q = D.subschemeι ≫ o := by
    dsimp only [e,Iso.trans_hom,Iso.symm_hom]
    rw [Category.assoc,sq.isoPullback_inv_snd,cut.isoPullback_hom_snd]
  refine ⟨e,eq,?_⟩
  change e.hom ≫ g ≫ Z.subschemeι ≫ px = _
  rw [← Category.assoc,eg,← Category.assoc,pb.w,Category.assoc,aproj]

end
end FanoThreefolds.PanelB.DegreeBound
end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.Divisors

universe u
namespace FanoThreefolds.PanelB.DegreeBound
noncomputable section

attribute [local instance] recognitionDivisorInvertible

/-- A pencil with one smooth integral surface member has a proper smooth geometrically
integral surface over the *function field of the whole parameter line*, allowing its arbitrary
base scheme and singularities of other members. The section at zero is the original section. -/
theorem markedPencil_generic_smooth_surface {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [Smooth f] [IsProper f] [IsIntegral X]
    (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H] (s t : Γ(H,⊤)) (nz : s ≠ 0)
    [IsIntegral (AlgebraicGeometry.zeroScheme X H s).subscheme] [Smooth ((AlgebraicGeometry.zeroScheme X H s).subschemeι ≫ f)]
    (dim : topologicalKrullDim (AlgebraicGeometry.zeroScheme X H s).subscheme = 2)
    {Y : Scheme.{u}} (g : Y ⟶ (DelPezzo.affinePencilIncidence H s t).subscheme)
    (q : Y ⟶ Spec (AffineSpace (ULift.{u} Unit) (Spec (.of k))).functionField)
    (sq : IsPullback g q ((DelPezzo.affinePencilIncidence H s t).subschemeι ≫ AffineSpace.map (ULift.{u} Unit) f)
      ((AffineSpace (ULift.{u} Unit) (Spec (.of k))).fromSpecStalk (genericPoint _))) :
    IsProper q ∧ Smooth q ∧ GeometricallyIntegral q ∧ IsIntegral Y ∧ topologicalKrullDim Y = 2 := by
  let N := ULift.{u} Unit
  let D := AlgebraicGeometry.zeroScheme X H s
  let Z := DelPezzo.affinePencilIncidence H s t
  let B := AffineSpace N (Spec (.of k))
  let p := B ↘ Spec (.of k)
  let m := AffineSpace.map N f
  let family := Z.subschemeι ≫ m
  let zero := AffineSpace.homOfVector (𝟙 (Spec (.of k))) (fun _ : N => 0)
  let j := AffineSpace.homOfVector (𝟙 X) (fun _ : N => 0)
  let pt := IsLocalRing.closedPoint k
  letI : Smooth m := MorphismProperty.of_isPullback (P := @Smooth) (AffineSpace.isPullback_map f).flip inferInstance
  letI : IsProper m := MorphismProperty.of_isPullback (P := @IsProper) (AffineSpace.isPullback_map f).flip inferInstance
  letI : IsProper family := inferInstanceAs (IsProper (Z.subschemeι ≫ m))
  letI : IsLocallyNoetherian B := LocallyOfFiniteType.isLocallyNoetherian p
  letI : LocallyOfFinitePresentation family := LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr IsProper.toLocallyOfFiniteType
  have eqZero : Z.comap j = D := by
    refine (DelPezzo.affinePencilIncidence_comap H s t (0 : Γ(X,⊤))).trans ?_
    exact congrArg (AlgebraicGeometry.zeroScheme X H) ((congrArg (s + ·) (zero_smul (Γ(X,⊤)) t)).trans (add_zero _))
  have cart : IsEffectiveCartierDivisor (Z.comap j) := by
    rw [eqZero]
    exact isEffectiveCartierDivisor_zeroScheme_of_ne_zero H s nz
  have fibre := DelPezzo.cartierFibre_of_cartesian_rationalSection p zero (AffineSpace.homOfVector_over _ _)
    m j f (DelPezzo.isPullback_affineLine_zeroSection f) Z cart
  obtain ⟨V,hV,hflat⟩ := DelPezzo.exists_mem_open_flat_of_cartierFibre m Z
    (AlgebraicGeometry.isLocallyPrincipal_zeroScheme _ _ _) (zero pt) fibre
  letI : Flat (family ∣_ V) := hflat
  letI : IsProper (family ∣_ V) := MorphismProperty.of_isPullback (P := @IsProper)
    (isPullback_morphismRestrict family V).flip inferInstance
  letI : IsLocallyNoetherian V.toScheme := LocallyOfFiniteType.isLocallyNoetherian V.ι
  letI : LocallyOfFinitePresentation (family ∣_ V) :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr IsProper.toLocallyOfFiniteType
  obtain ⟨i,hi⟩ := DelPezzo.exists_isPullback_affinePencil_zero f H s t
  obtain ⟨zV,iV,hzV,_,pb⟩ := DelPezzo.exists_isPullback_member_restrict family zero (D.subschemeι ≫ f) i hi V hV
  obtain ⟨W,hW,smW⟩ := DelPezzo.exists_mem_open_smooth_of_cartesian_member
    (family ∣_ V) zV iV (D.subschemeι ≫ f) pb pt
  let U := V.ι ''ᵁ W
  have hu : zero pt ∈ U := ⟨zV pt,hW,congrArg (fun a : Spec (.of k) ⟶ B => a pt) hzV⟩
  letI : Smooth (family ∣_ U) :=
    (MorphismProperty.arrow_mk_iso_iff @Smooth (morphismRestrictRestrict family V W)).mp smW
  letI : IsProper (family ∣_ U) := MorphismProperty.of_isPullback (P := @IsProper)
    (isPullback_morphismRestrict family U).flip inferInstance
  obtain ⟨V',hv',_,_,all⟩ := DelPezzo.exists_open_surface_fibres_on_smooth_proper_locus
    family zero i (D.subschemeι ≫ f) hi dim U hu
  apply all B.functionField (B.fromSpecStalk (genericPoint B)) Y g q sq
  rw [Scheme.fromSpecStalk_closedPoint]
  exact (genericPoint_specializes (zero pt)).mem_open V'.isOpen hv'

/-- The actual generic fibre of the supplied marked pencil has the two Cartier components
and the integral H,A generators. Its field is the original parameter function field. -/
theorem markedPencil_generic_surface_and_generators {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [Smooth f] [IsProper f] [IsNoetherian X] [IsIntegral X]
    (H : X.Modules) [invH : Stacks.Ample.IsInvertibleModule X H] (s t : Γ(H,⊤)) (ns : s ≠ 0) (nt : t ≠ 0)
    (amp : Scheme.Modules.IsAmple X H)
    (gen : Function.Surjective (zmultiplesHom X.picardGroup (X.picardClass H invH)))
    [IsIntegral (AlgebraicGeometry.zeroScheme X H s).subscheme] [Smooth ((AlgebraicGeometry.zeroScheme X H s).subschemeι ≫ f)]
    (dim : topologicalKrullDim (AlgebraicGeometry.zeroScheme X H s).subscheme = 2)
    (A B : X.IdealSheafData) [IsIntegral A.subscheme] [IsIntegral B.subscheme]
    (dA : topologicalKrullDim A.subscheme = 1) (dB : topologicalKrullDim B.subscheme = 1) (ne : A ≠ B)
    (base : AlgebraicGeometry.zeroScheme X H s ⊔ AlgebraicGeometry.zeroScheme X H t = Scheme.IdealSheafData.vanishingIdeal (A.support ⊔ B.support)) :
    let P := AffineSpace (ULift.{u} Unit) (Spec (.of k))
    let η := P.fromSpecStalk (genericPoint P)
    let family := (DelPezzo.affinePencilIncidence H s t).subschemeι ≫ AffineSpace.map (ULift.{u} Unit) f
    let Y := pullback family η
    let g := pullback.fst family η
    let q := pullback.snd family η
    let r := markedPencilToOriginal H s t g
    let E := A.comap r
    let F := B.comap r
    IsProper q ∧ Smooth q ∧ GeometricallyIntegral q ∧ IsIntegral Y ∧ topologicalKrullDim Y = 2 ∧
      ∃ (e : IsEffectiveCartierDivisor E) (v : IsEffectiveCartierDivisor F),
        IsIntegral E.subscheme ∧ IsIntegral F.subscheme ∧ E ≠ F ∧
        (AlgebraicGeometry.zeroScheme X H t).comap r = E * F ∧
        ∀ x : Y.picardGroup, ∃ n m : ℤ, x = n • Stacks.Picard.schemePullbackClassHom r
          (X.picardClass H invH) + m • @picardClass Y E e := by
  intro P η family Y g q r E F
  have fibre := IsPullback.of_hasPullback family η
  obtain ⟨pr,sm,geo,intY,dy⟩ := markedPencil_generic_smooth_surface f H s t ns dim g q fibre
  letI : Smooth q := sm
  letI : IsIntegral Y := intY
  exact ⟨pr,sm,geo,intY,dy,markedPencil_generic_picard f H s t nt amp gen A B dA dB ne base g q fibre dy⟩

end
end FanoThreefolds.PanelB.DegreeBound
end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite TopologicalSpace Stacks.Divisors

universe u
namespace FanoThreefolds.PanelB.DegreeBound
noncomputable section

attribute [local instance] recognitionDivisorInvertible FanoThreefolds.recognitionTwistsMonoidal

/-- On any algebraically closed field-valued pencil member that is a smooth integral
surface, the original H is the anticanonical class and its square is the original cube. -/
theorem markedPencil_adjoint_member {k L : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [Field L] [IsAlgClosed L] [CharZero L] {X Y : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [hX : IsProjectiveVariety k f] [Smooth f]
    (dx : topologicalKrullDim X = 3) (H : X.Modules) [invH : Stacks.Ample.IsInvertibleModule X H]
    (amp : Scheme.Modules.IsAmple X H) (root : Nonempty (sheafDual (canonicalBundle f) ≅ H ⊗ H))
    (s t : Γ(H,⊤)) (h : Spec (.of L) ⟶ AffineSpace (ULift.{u} Unit) (Spec (.of k)))
    (g : Y ⟶ (DelPezzo.affinePencilIncidence H s t).subscheme) (q : Y ⟶ Spec (.of L))
    (sq : IsPullback g q ((DelPezzo.affinePencilIncidence H s t).subschemeι ≫ AffineSpace.map (ULift.{u} Unit) f) h)
    [Smooth q] [IsIntegral Y] (dimY : topologicalKrullDim Y = 2) :
    ∃ surf : DelPezzo.IsSmoothProjectiveIntegralSurface q,
      DelPezzo.IntrinsicAnticanonicalAmple q ∧
      DelPezzo.CanonicalSquareIs q (selfIntersectionNumber k f (𝟙 X) 3 dx.le H) ∧
      Stacks.Picard.schemePullbackClassHom (markedPencilToOriginal H s t g) (X.picardClass H invH) =
        -DelPezzo.CubicPicard.canonical q surf := by
  let N := ULift.{u} Unit
  let fieldMap := h ≫ (AffineSpace N (Spec (.of k)) ↘ Spec (.of k))
  let X' := pullback f fieldMap
  let b := pullback.fst f fieldMap
  let o := pullback.snd f fieldMap
  let V := (Scheme.Modules.pullback b).obj H
  letI : Stacks.Ample.IsInvertibleModule X' V := isInvertible_pullbackObj b H
  let w : Γ(V,⊤) := pullbackGlobalSections b H s +
    o.appTop (h.appTop (AffineSpace.coord (Spec (.of k)) (ULift.up ()))) • pullbackGlobalSections b H t
  let D := AlgebraicGeometry.zeroScheme X' V w
  let i := D.subschemeι
  let r := markedPencilToOriginal H s t g
  letI : Algebra k L := (Spec.preimage fieldMap).hom.toAlgebra
  have actual : specMapAlgebraMap k L = fieldMap := Spec.map_preimage fieldMap
  have ambient : IsPullback b o f (specMapAlgebraMap k L) := by
    rw [actual]; exact IsPullback.of_hasPullback f fieldMap
  obtain ⟨projective,dimX',smX',ampV,rootV,volume⟩ :=
    polarized_threefold_field_extension b o f ambient dx H amp root
  letI : IsProjectiveVariety L o := projective
  letI : Smooth o := smX'
  letI : IsIntegral X' := projective.toIsVariety.toIsIntegral
  obtain ⟨e,overField,overX⟩ := markedPencil_member_equation f H s t h g q sq
  change D.subscheme ≅ Y at e
  change e.hom ≫ q = i ≫ o at overField
  change e.hom ≫ r = i ≫ b at overX
  letI : IsIntegral D.subscheme := IsIntegral.of_isIso e.inv
  have smD : Smooth (i ≫ o) := by rw [← overField]; infer_instance
  have dimD : topologicalKrullDim D.subscheme = 2 :=
    (IsHomeomorph.topologicalKrullDim_eq _ (Scheme.homeoOfIso e).isHomeomorph).trans dimY
  have nz : w ≠ 0 := by
    intro zero
    have bot : D = ⊥ := by
      change AlgebraicGeometry.zeroScheme X' V w = ⊥
      rw [zero,AlgebraicGeometry.zeroScheme_zero]
    letI : IsIso i := (Scheme.isIso_subschemeι_iff_eq_bot D).2 bot
    have z := IsHomeomorph.topologicalKrullDim_eq _ i.homeomorph.isHomeomorph
    rw [dimD,dimX'] at z
    exact (by decide : (2 : WithBot ℕ∞) ≠ 3) z
  let v := sectionsOfTop V w
  have ev : v.eval (op ⊤) = w := sectionsOfTop_eval_top V w
  have reg := isRegularSection_of_eval_top_ne_zero V v (ev.trans_ne nz)
  let D' := AlgebraicGeometry.zeroScheme X' V (v.eval (op ⊤))
  have cut : D' = D := congrArg (AlgebraicGeometry.zeroScheme X' V) ev
  let properties (J : X'.IdealSheafData) : Prop :=
    let m := J.subschemeι ≫ o
    DelPezzo.IsSmoothProjectiveIntegralSurface m ∧
      Nonempty ((Scheme.Modules.pullback J.subschemeι).obj V ≅ DelPezzo.anticanonicalBundle m) ∧
      DelPezzo.IntrinsicAnticanonicalAmple m ∧
      DelPezzo.CanonicalSquareIs m (selfIntersectionNumber L o (𝟙 X') 3 dimX'.le V)
  have cutProperties : properties D' := adjointSurface_of_regular_member o dimX' V ampV rootV v reg
    ((congrArg (fun J : X'.IdealSheafData => Smooth (J.subschemeι ≫ o)) cut).mpr smD)
    ((congrArg (fun J : X'.IdealSheafData => IsIntegral J.subscheme) cut).mpr
      (inferInstance : IsIntegral D.subscheme))
    ((congrArg (fun J : X'.IdealSheafData => topologicalKrullDim J.subscheme = 2) cut).mpr dimD)
  obtain ⟨surf,polar,anti,degree⟩ := (congrArg properties cut).mp cutProperties
  let polarX : (Scheme.Modules.pullback (i ≫ b)).obj H ≅ DelPezzo.anticanonicalBundle (i ≫ o) :=
    ((Scheme.Modules.pullbackComp i b).app H).symm ≪≫ polar.some
  exact unmarked_geometric_surface_transport (i ≫ o) q (i ≫ b) r e overField overX H _ surf anti
    ((congrArg (DelPezzo.CanonicalSquareIs (i ≫ o)) volume).mp degree) polarX

/-- After extending the genuine pencil function field to an algebraically closed field, the
same fibre used for Picard descent is a del Pezzo surface of degree H³, with its class equality
inside the Picard group of that very fibre. -/
theorem markedPencil_geometric_generic_invariants {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [hX : IsProjectiveVariety k f] [Smooth f]
    (dx : topologicalKrullDim X = 3) (H : X.Modules) [invH : Stacks.Ample.IsInvertibleModule X H]
    (amp : Scheme.Modules.IsAmple X H) (root : Nonempty (sheafDual (canonicalBundle f) ≅ H ⊗ H))
    (s t : Γ(H,⊤)) (ns : s ≠ 0) [IsIntegral (AlgebraicGeometry.zeroScheme X H s).subscheme]
    [Smooth ((AlgebraicGeometry.zeroScheme X H s).subschemeι ≫ f)] (dim : topologicalKrullDim (AlgebraicGeometry.zeroScheme X H s).subscheme = 2)
    (L : Type u) [Field L] [Algebra (AffineSpace (ULift.{u} Unit) (Spec (.of k))).functionField L]
    [IsAlgClosed L] [CharZero L] :
    let P := AffineSpace (ULift.{u} Unit) (Spec (.of k))
    let K := P.functionField
    let η := P.fromSpecStalk (genericPoint P)
    let family := (DelPezzo.affinePencilIncidence H s t).subschemeι ≫ AffineSpace.map (ULift.{u} Unit) f
    let g := pullback.fst family η
    let q := pullback.snd family η
    let τ := specMapAlgebraMap K L
    let b := pullback.fst q τ
    let o := pullback.snd q τ
    ∃ surf : DelPezzo.IsSmoothProjectiveIntegralSurface o,
      DelPezzo.IntrinsicAnticanonicalAmple o ∧
      DelPezzo.CanonicalSquareIs o (selfIntersectionNumber k f (𝟙 X) 3 dx.le H) ∧
      Stacks.Picard.schemePullbackClassHom b
        (Stacks.Picard.schemePullbackClassHom (markedPencilToOriginal H s t g) (X.picardClass H invH)) =
        -DelPezzo.CubicPicard.canonical o surf := by
  intro P K η family g q τ b o
  letI : IsIntegral X := hX.toIsVariety.toIsIntegral
  letI : IsProper f := isProper_of_isProjectiveMorphism f hX.isProjective
  let member := IsPullback.of_hasPullback family η
  obtain ⟨_,sm,geo,_,dk⟩ := markedPencil_generic_smooth_surface f H s t ns dim g q member
  letI : Smooth q := sm
  letI : GeometricallyIntegral q := geo
  letI : Smooth o := inferInstanceAs (Smooth (pullback.snd q τ))
  let pb := IsPullback.of_hasPullback q τ
  letI : IsIntegral (pullback q τ) := geo.1 τ _ _ pb
  have dl : topologicalKrullDim (pullback q τ : Scheme.{u}) = 2 := (topologicalKrullDim_baseChange K L b o q pb).trans dk
  obtain ⟨surf,anti,square,cl⟩ := markedPencil_adjoint_member f dx H amp root s t (τ ≫ η) (b ≫ g) o
    (pb.paste_horiz member) dl
  refine ⟨surf,anti,square,?_⟩
  have tri : b ≫ markedPencilToOriginal H s t g = markedPencilToOriginal H s t (b ≫ g) := by
    simp only [markedPencilToOriginal,Category.assoc]
  exact (Stacks.Picard.schemePullbackClass_comp b (markedPencilToOriginal H s t g) (X.picardClass H invH)).trans
    ((congrArg (fun a => Stacks.Picard.schemePullbackClassHom a (X.picardClass H invH)) tri).trans cl)

end
end FanoThreefolds.PanelB.DegreeBound
end

