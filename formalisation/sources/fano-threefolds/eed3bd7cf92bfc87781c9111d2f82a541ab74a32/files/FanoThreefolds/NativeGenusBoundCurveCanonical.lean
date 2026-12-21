import FanoThreefolds.PanelEPointFiniteBase
import MMP.AlgebraicGeometry.Resolution.SmoothCentreBlowup
import MMP.AlgebraicGeometry.Resolution.Surface.NegativeDefinite.LogDiscrepancyVector
import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContraction
import MMP.AlgebraicGeometry.Divisor.SmoothDivisorAdjunction
import MMP.AlgebraicGeometry.Divisor.DivisorialPullback
import MMP.AlgebraicGeometry.Intersection.Surface.Symmetry
import StacksFrontier.AlgebraicGeometry.ProductFamilyTwist.Basic
import DelPezzo.CubicLinesPicardClasses

/-! A smooth integral curve in a smooth projective threefold has codimension
two. Its blowup is again smooth and projective, and the anticanonical class
is the pulled-back anticanonical class minus the exceptional divisor. -/

open AlgebraicGeometry CategoryTheory MonoidalCategory TopologicalSpace
open MMP.Threefold.Resolution
open Stacks.Divisors (divisorSheaf picardClass IsEffectiveCartierDivisor)
open Stacks.Picard (schemePullbackClassHom)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Conic

attribute [local instance] recognitionDivisorInvertible
@[instance_reducible] noncomputable local instance curveTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {C X Y : Scheme.{u}}

private theorem curve_codimension (s : Y ⟶ Spec (.of k))
    [IsIntegral Y] [LocallyOfFiniteType s] (dim : topologicalKrullDim Y = 3)
    (Z : IrreducibleCloseds Y) (one : topologicalKrullDim (Z : Set Y) = 1) :
    (2 : ℕ∞) = codimension Z := by
  obtain ⟨η,hη⟩ := QuasiSober.sober Z.isIrreducible Z.isClosed
  obtain rfl : IrreducibleCloseds.closureSingleton η = Z := SetLike.coe_injective hη
  rw [MMP.Flips.codimension_closureSingleton]
  have sum := MMP.Flips.topologicalKrullDim_closure_singleton_add_coheight s η
  change topologicalKrullDim (closure {η} : Set Y) = 1 at one
  rw [one,dim] at sum
  have eq : (1 + Order.coheight η : ℕ∞) = 3 := WithBot.coe_injective (by
    rw [WithBot.coe_add]
    exact sum)
  generalize Order.coheight η = c at eq ⊢
  induction c using ENat.recTopCoe with
  | top => simp at eq
  | coe n =>
    have : 1+n = 3 := by exact_mod_cast eq
    norm_cast
    omega

private theorem centre_data [IsIntegral C] (s : Y ⟶ Spec (.of k))
    [IsIntegral Y] [Smooth s] (dim : topologicalKrullDim Y = 3)
    (i : C ⟶ Y) [IsClosedImmersion i] [Smooth (i ≫ s)] (dc : topologicalKrullDim C = 1) :
    MMP.Resolution.IsSmoothBlowup s i.ker ∧
    ∃ irr : IsIrreducible (i.ker.support : Set Y),
      (2 : ℕ∞) = codimension (⟨i.ker.support,irr,i.ker.support.isClosed⟩ : IrreducibleCloseds Y) := by
  let e : C ≅ i.ker.subscheme := asIso i.toImage
  have comm : e.inv ≫ i = i.ker.subschemeι := e.inv_comp_eq.mpr i.toImage_imageι.symm
  letI : Smooth (i.ker.subschemeι ≫ s) := by rw [← comm,Category.assoc]; infer_instance
  have irr : IsIrreducible (i.ker.support : Set Y) := by
    have eq : (i.ker.support : Set Y) = Set.range i := by
      rw [Scheme.Hom.support_ker,i.isClosedEmbedding.isClosed_range.closure_eq]
    rw [eq, ← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image _ i.continuous.continuousOn
  have one : topologicalKrullDim (i.ker.support : Set Y) = 1 := by
    rw [← i.ker.range_subschemeι,topologicalKrullDim_range_eq i.ker.subschemeι]
    exact (IsHomeomorph.topologicalKrullDim_eq _ e.inv.homeomorph.isHomeomorph).trans dc
  exact ⟨⟨MMP.Resolution.isSmoothScheme_of_smooth s,
    MMP.Resolution.isSmoothScheme_of_smooth (i.ker.subschemeι ≫ s)⟩,irr,
    curve_codimension s dim ⟨i.ker.support,irr,i.ker.support.isClosed⟩ one⟩

set_option maxHeartbeats 650000 in
theorem curve_blowup_formula [IsAlgClosed k] [CharZero k] [IsIntegral C]
    (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim Y = 3)
    (i : C ⟶ Y) [IsClosedImmersion i] [Smooth (i ≫ s)] (dc : topologicalKrullDim C = 1) :
    let I := i.ker
    let f := blowUpToBase I
    I ≠ ⊥ ∧ IsProjectiveVariety k (f ≫ s) ∧ Smooth (f ≫ s) ∧
      topologicalKrullDim (blowUp I) = 3 ∧
      Nonempty (canonicalBundle (f ≫ s) ≅ (Scheme.Modules.pullback f).obj
        (canonicalBundle s) ⊗ divisorSheaf (exceptionalIdeal I)) := by
  let I := i.ker
  let f := blowUpToBase I
  letI hv : IsVariety k s := vy.toIsVariety
  letI : IsIntegral Y := hv.toIsIntegral
  letI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace s
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian s
  letI : IsNormal Y := isNormal_of_isRegular Y (isRegular_of_smooth_over_field s)
  obtain ⟨centre,irr,cod⟩ := centre_data s dim i dc
  have h1 : 1 ≤ codimension (⟨I.support,irr,I.support.isClosed⟩ : IrreducibleCloseds Y) :=
    cod ▸ (by decide : (1 : ℕ∞) ≤ 2)
  letI : IsIntegral (blowUp I) := isIntegral_blowUp_of_one_le_codimension I irr h1
  letI : IsDominant f := isDominant_blowUpToBase I irr h1
  obtain ⟨v,sm,_,_,_,proj,_,_,_,P,hP,formula⟩ :=
    isVariety_smooth_blowUpToBase_canonicalDivisor_picardGroup s hv I centre irr
      (c := 2) cod (by decide)
  letI : Smooth (f ≫ s) := sm
  letI : IsProjectiveVariety k (f ≫ s) := proj vy
  letI : CompactSpace (blowUp I) := QuasiCompact.compactSpace_of_compactSpace (f ≫ s)
  letI : IsLocallyNoetherian (blowUp I) := LocallyOfFiniteType.isLocallyNoetherian (f ≫ s)
  letI : IsNormal (blowUp I) := isNormal_of_isRegular _ (isRegular_of_smooth_over_field (f ≫ s))
  have ds : topologicalKrullDim (blowUp I) = 3 := topologicalKrullDim_blowUp s I centre irr h1 (d:=3) dim
  refine ⟨ne_bot_of_one_le_codimension I irr h1,proj vy,sm,ds,?_⟩
  have wsm := MMP.Resolution.isSmoothScheme_of_smooth (f ≫ s)
  obtain ⟨K,hK⟩ := MMP.Mori.exists_isCanonicalDivisor_of_isSmoothScheme s centre.1 (n := 3) dim
  let D := K.pullback (MMP.Fourfold.isCartier_of_isSmoothScheme centre.1 K)
    (MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant f K)
  let F : MMP.Mori.Divisor (blowUp I) := Finsupp.single P 1
  have can : (D+F).IsCanonicalDivisor (f ≫ s) 3 := by
    have step : (D + (1 : ℤ) • F).IsCanonicalDivisor (f ≫ s) 3 := (formula 3 K hK).1
    rw [one_smul] at step
    exact step
  obtain ⟨base⟩ := MMP.Mori.nonempty_divisorialSheaf_iso_of_isCanonicalDivisor centre.1 hK
  obtain ⟨up⟩ := MMP.Mori.nonempty_divisorialSheaf_iso_of_isCanonicalDivisor wsm can
  have hD := MMP.Fourfold.isCartier_of_isSmoothScheme wsm D
  have hF := MMP.Fourfold.isCartier_of_isSmoothScheme wsm F
  obtain ⟨pull⟩ := MMP.Mori.Divisor.nonempty_divisorialSheaf_pullback_iso
    (MMP.Fourfold.isCartier_of_isSmoothScheme centre.1 K) f
    (MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant f K)
  obtain ⟨prime⟩ := nonempty_divisorialSheaf_single_iso_invertibleSheaf' P
    (hP.symm ▸ Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal I) hF
  let e : F.divisorialSheaf ≅ divisorSheaf (exceptionalIdeal I) :=
    prime ≪≫ eqToIso (congrArg divisorSheaf hP)
  exact ⟨up.symm ≪≫ (hD.divisorialSheafTensorIso hF).symm ≪≫
    ((pull ≪≫ (Scheme.Modules.pullback f).mapIso base) ⊗ᵢ e)⟩

private theorem canonical_line (s : X ⟶ Spec (.of k)) [v : IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3) : Stacks.Ample.IsInvertibleModule X (canonicalBundle s) := by
  letI := v.toIsVariety
  letI := MMP.Intersection.smoothOfRelativeDimension_of_isVariety s 3 dim
  exact Stacks.Discriminant.isInvertible_relativeDifferentialForms s 3

private theorem canonical_pair (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3) :
    letI := canonical_line s dim
    letI := PanelG.threefoldAnticanonicalInvertible s dim
    pointLineClass (sheafDual (canonicalBundle s)) + pointLineClass (canonicalBundle s) = 0 := by
  let K := canonicalBundle s
  let H := sheafDual K
  letI := canonical_line s dim
  letI := PanelG.threefoldAnticanonicalInvertible s dim
  letI : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 K :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 (canonical_line s dim)
  let e : H ⊗ K ≅ SheafOfModules.unit X.ringCatSheaf :=
    @asIso _ _ _ _ (Stacks.SheafOfModules.evaluation X.presheaf X.ringCatSheaf.2 K)
      (Stacks.SheafOfModules.Invertible.isIso_evaluation X.presheaf X.ringCatSheaf.2 K)
  exact (Stacks.SheafOfModules.picardClass_schemeTensor X H K _ _).symm.trans
    ((X.picardClass_eq_zero_iff _ _).2 ⟨e⟩)

private theorem from_formula (s : Y ⟶ Spec (.of k)) [IsProjectiveVariety k s]
    [Smooth s] (dy : topologicalKrullDim Y = 3) (f : X ⟶ Y)
    [IsProjectiveVariety k (f ≫ s)] [Smooth (f ≫ s)] (dx : topologicalKrullDim X = 3)
    (E : X.IdealSheafData) [IsEffectiveCartierDivisor E]
    (can : canonicalBundle (f ≫ s) ≅ (Scheme.Modules.pullback f).obj (canonicalBundle s) ⊗
      divisorSheaf E) :
    letI := PanelG.threefoldAnticanonicalInvertible s dy
    letI := PanelG.threefoldAnticanonicalInvertible (f ≫ s) dx
    pointLineClass (sheafDual (canonicalBundle (f ≫ s))) =
      schemePullbackClassHom f (pointLineClass (sheafDual (canonicalBundle s))) - picardClass E := by
  let K := canonicalBundle s
  let H := sheafDual K
  let W := canonicalBundle (f ≫ s)
  let A := sheafDual W
  let Z := (Scheme.Modules.pullback f).obj K
  let D := divisorSheaf E
  let R := schemePullbackClassHom f
  letI := canonical_line s dy
  letI := canonical_line (f ≫ s) dx
  letI := PanelG.threefoldAnticanonicalInvertible s dy
  letI := PanelG.threefoldAnticanonicalInvertible (f ≫ s) dx
  letI := isInvertible_pullbackObj f K
  have eq : R (pointLineClass K) = pointLineClass Z :=
    DelPezzo.CubicPicard.pullbackClass_of_iso f K Z _ _ (Iso.refl _)
  have plus : pointLineClass Z + picardClass E = pointLineClass W :=
    (Stacks.SheafOfModules.picardClass_schemeTensor X Z D _ _).symm.trans
      ((X.picardClass_eq_iff _ _ _ _).2 ⟨can.symm⟩)
  have u : pointLineClass A + pointLineClass W = 0 := canonical_pair (f ≫ s) dx
  have c : pointLineClass H + pointLineClass K = 0 := canonical_pair s dy
  have sum : (pointLineClass A + picardClass E) + R (pointLineClass K) =
      R (pointLineClass H) + R (pointLineClass K) := by
    rw [add_assoc,add_comm (picardClass E),← map_add,c,map_zero,eq,plus,u]
  exact eq_sub_of_add_eq (add_right_cancel sum)

theorem curve_blowup_anticanonical [IsAlgClosed k] [CharZero k] [IsIntegral C]
    (s : Y ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dy : topologicalKrullDim Y = 3)
    (i : C ⟶ Y) [IsClosedImmersion i] [Smooth (i ≫ s)] (dc : topologicalKrullDim C = 1) :
    let f := blowUpToBase i.ker
    i.ker ≠ ⊥ ∧ ∃ (v : IsProjectiveVariety k (f ≫ s)) (sm : Smooth (f ≫ s))
      (dx : topologicalKrullDim (blowUp i.ker) = 3),
      letI := v
      letI := sm
      letI := PanelG.threefoldAnticanonicalInvertible s dy
      letI := PanelG.threefoldAnticanonicalInvertible (f ≫ s) dx
      pointLineClass (sheafDual (canonicalBundle (f ≫ s))) =
        schemePullbackClassHom f (pointLineClass (sheafDual (canonicalBundle s))) -
          picardClass (exceptionalIdeal i.ker) := by
  obtain ⟨nz,proj,sm,dx,⟨can⟩⟩ := curve_blowup_formula s dy i dc
  letI := proj
  letI := sm
  exact ⟨nz,proj,sm,dx,from_formula s dy (blowUpToBase i.ker) dx (exceptionalIdeal i.ker) can⟩

end FanoThreefolds.PanelE.GenusBound.Conic
