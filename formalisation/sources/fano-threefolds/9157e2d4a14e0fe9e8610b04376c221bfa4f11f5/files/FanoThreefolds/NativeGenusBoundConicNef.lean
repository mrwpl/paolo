import FanoThreefolds.NativeGenusBoundNefWithFixed
import FanoThreefolds.NativeGenusBoundConicSmall

/-! Residual systems on a Fano blowup. It suffices for their restrictions
to the exceptional divisor to be nef. In particular this allows fixed
exceptional multiplicity on the blowup of a free conic. -/

open AlgebraicGeometry CategoryTheory MonoidalCategory
open Stacks.Divisors (IsEffectiveCartierDivisor picardClass)
open Stacks.Picard (schemePullbackClassHom)
open MMP.Mori (IsNef degreeOn)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Conic
open LowGenus Point Flag

attribute [local instance] recognitionDivisorInvertible
@[instance_reducible] noncomputable local instance conicNefTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X Y C : Scheme.{u}}

private theorem degree_nonnegative [IsIntegral C]
    (s : Y ⟶ Spec (.of k)) [IsProper s] (φ : C ⟶ Y) [IsProper (φ ≫ s)]
    (d : topologicalKrullDim C = 1)
    (M : Y.Modules) [Stacks.Ample.IsInvertibleModule Y M] (amp : Scheme.Modules.IsAmple Y M) :
    0 ≤ degreeOn k s φ d.le M := by
  letI : IsCurve k (φ ≫ s) := (isCurve_iff k (φ ≫ s)).2 ⟨{
    toIsIntegral := inferInstance
    toIsSeparated := IsProper.toIsSeparated (f := φ ≫ s)
    toLocallyOfFiniteType := IsProper.toLocallyOfFiniteType (f := φ ≫ s)
    toQuasiCompact := ⟨fun _ _ hU => (φ ≫ s).isProperMap.isCompact_preimage hU⟩ },d⟩
  by_cases pt : ∃ y : Y, Set.range φ = {y}
  · exact (MMP.Mori.degreeOn_eq_zero_of_range_eq_singleton s φ M pt).ge
  letI : IsProper φ := IsProper.of_comp φ s
  letI : IsProper (φ.imageι ≫ s) := isProper_imageι_comp φ s
  letI : IsCurve k (φ.imageι ≫ s) := MMP.Mori.isCurve_imageι_comp s φ pt
  letI : IsFinite φ.toImage := isFinite_of_not_constant k (φ ≫ s) (φ.imageι ≫ s) φ.toImage
    (by rw [← Category.assoc,φ.toImage_imageι]) (MMP.Mori.not_exists_toImage_eq φ pt)
  letI : IsFinite φ := φ.toImage_imageι ▸ (inferInstance : IsFinite (φ.toImage ≫ φ.imageι))
  exact (invertibleCurveDegree_pos_of_isAmple_of_isCurve k
    (φ ≫ s) d.le _ (isAmple_pullback_of_isFinite φ M amp)).le

theorem pullback_ample_nef (q : X ⟶ Spec (.of k)) (s : Y ⟶ Spec (.of k)) [IsProper s]
    (f : X ⟶ Y) (comm : f ≫ s = q)
    (L : Y.Modules) [Stacks.Ample.IsInvertibleModule Y L] (amp : Scheme.Modules.IsAmple Y L) :
    IsNef k q (picardRep (schemePullbackClassHom f (pointLineClass L))) := by
  let a := schemePullbackClassHom f (pointLineClass L)
  let M := (Scheme.Modules.pullback f).obj L
  letI : Stacks.Ample.IsInvertibleModule X M := isInvertible_pullbackObj f L
  have cls : a = pointLineClass M :=
    DelPezzo.CubicPicard.pullbackClass_of_iso f L M _ _ (Iso.refl _)
  obtain ⟨e⟩ := (X.picardClass_eq_iff (picardRep a) M _ _).mp
    ((picardClass_picardRep a).trans cls)
  intro C i closed int proper d
  letI : IsProper ((i ≫ f) ≫ s) := by rw [Category.assoc,comm]; exact proper
  have eq : degreeOn k q i d.le (picardRep a) = degreeOn k s (i ≫ f) d.le L :=
    (MMP.Mori.degreeOn_eq_of_iso k q i d.le e).trans
      (MMP.Mori.degreeOn_pullback_eq_degreeOn_comp q s f i comm d.le L)
  exact (degree_nonnegative s (i ≫ f) d L amp).trans_eq eq.symm

theorem nef_sum_multiple (q : X ⟶ Spec (.of k)) [IsProper q] (a b : X.picardGroup)
    (ha : IsNef k q (picardRep a)) (hb : IsNef k q (picardRep b)) (r : ℕ) :
    IsNef k q (picardRep (a + (r : ℤ) • b)) := by
  have cls : pointLineClass (picardRep (a + (r : ℤ) • b)) =
      (1 : ℤ) • pointLineClass (picardRep a) + (r : ℤ) • pointLineClass (picardRep b) := by
    rw [one_smul]
    exact (picardClass_picardRep _).trans
      (congrArg₂ (· + ·) (picardClass_picardRep a).symm
        (congrArg (fun x : X.picardGroup => (r : ℤ) • x) (picardClass_picardRep b).symm))
  intro C i closed int proper d
  have eq := Movable.degree_of_class q i d.le (picardRep a) (picardRep b) _ 1 (r : ℤ) cls
  exact (add_nonneg (mul_nonneg (by decide : (0 : ℤ) ≤ 1) (ha C i d))
    (mul_nonneg (by positivity : (0 : ℤ) ≤ (r : ℤ)) (hb C i d))).trans_eq eq.symm

private theorem on_closed [IsIntegral C] (q : X ⟶ Spec (.of k)) [IsProper q]
    (e : Y ⟶ X) [IsClosedImmersion e] (M : X.Modules) [Stacks.Ample.IsInvertibleModule X M]
    (nef : IsNef k (e ≫ q) (picardRep (schemePullbackClassHom e (pointLineClass M))))
    (i : C ⟶ Y) [IsClosedImmersion i] (d : topologicalKrullDim C = 1) :
    0 ≤ degreeOn k q (i ≫ e) d.le M := by
  let a := schemePullbackClassHom e (pointLineClass M)
  let P := (Scheme.Modules.pullback e).obj M
  letI : Stacks.Ample.IsInvertibleModule Y P := isInvertible_pullbackObj e M
  have cls : a = pointLineClass P :=
    DelPezzo.CubicPicard.pullbackClass_of_iso e M P _ _ (Iso.refl _)
  obtain ⟨u⟩ := (Y.picardClass_eq_iff (picardRep a) P _ _).mp
    ((picardClass_picardRep a).trans cls)
  exact (nef C i d).trans_eq ((MMP.Mori.degreeOn_eq_of_iso k (e ≫ q) i d.le u).trans
    (MMP.Mori.degreeOn_pullback_eq_degreeOn_comp (e ≫ q) q e i rfl d.le M))

theorem on_support (q : X ⟶ Spec (.of k)) [IsProper q] (D : X.IdealSheafData)
    (M : X.Modules) [Stacks.Ample.IsInvertibleModule X M]
    (nef : IsNef k (D.subschemeι ≫ q)
      (picardRep (schemePullbackClassHom D.subschemeι (pointLineClass M))))
    (I : X.IdealSheafData) [IsIntegral I.subscheme]
    (d : topologicalKrullDim I.subscheme = 1) (inside : I.support ≤ D.support) :
    0 ≤ degreeOn k q I.subschemeι d.le M := by
  have le : D ≤ I := (Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.mp inside).trans
    (I.eq_vanishingIdeal_of_isReduced_subscheme I.support rfl).ge
  let i := Scheme.IdealSheafData.inclusion le
  have eq : i ≫ D.subschemeι = I.subschemeι := Scheme.IdealSheafData.inclusion_subschemeι le
  letI : IsClosedImmersion (i ≫ D.subschemeι) := by rw [eq]; infer_instance
  letI : IsClosedImmersion i := IsClosedImmersion.of_comp_isClosedImmersion i D.subschemeι
  have pos (j : I.subscheme ⟶ X) [IsClosedImmersion j] (fac : i ≫ D.subschemeι = j) :
      0 ≤ degreeOn k q j d.le M := by
    subst j
    exact on_closed q D.subschemeι M nef i d
  exact pos I.subschemeι eq

/-- A section threshold for nefness of the full class on the blowup. -/
def ResidualNef (q : X ⟶ Spec (.of k)) (H E : X.picardGroup) : Prop :=
  ∀ r : ℕ, 2 ≤ sections q (H - (r : ℤ) • E) → IsNef k q (picardRep (H - (r : ℤ) • E))

private theorem sections_nontrivial (k : Type u) [Field k] (V : Type*) [AddCommGroup V]
    [Module k V] (rank : 2 ≤ Module.finrank k V) : Nontrivial V :=
  Module.nontrivial_of_finrank_pos (R := k) (by omega)

set_option maxHeartbeats 800000 in
theorem residual_nef [IsAlgClosed k] [CharZero k]
    (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s] [Smooth s]
    (dy : topologicalKrullDim Y = 3) {v : ℤ} (vol : AtVolume s dy v)
    (I : Y.IdealSheafData) (nz : I ≠ ⊥)
    [vx : IsProjectiveVariety k (blowUpToBase I ≫ s)] [Smooth (blowUpToBase I ≫ s)]
    (dx : topologicalKrullDim (blowUp I) = 3)
    (amp : letI := PanelG.threefoldAnticanonicalInvertible (blowUpToBase I ≫ s) dx
           Scheme.Modules.IsAmple (blowUp I) (sheafDual (canonicalBundle (blowUpToBase I ≫ s)))) :
    letI := PanelG.threefoldAnticanonicalInvertible s dy
    letI := Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal I
    let f := blowUpToBase I
    let q := f ≫ s
    let H := schemePullbackClassHom f (pointLineClass (sheafDual (canonicalBundle s)))
    let D := exceptionalIdeal I
    let R := schemePullbackClassHom D.subschemeι
    IsNef k (D.subschemeι ≫ q) (picardRep (R H)) →
    IsNef k (D.subschemeι ≫ q) (picardRep (-(R (picardClass D)))) →
    ResidualNef q H (picardClass D) := by
  let f := blowUpToBase I
  let q := f ≫ s
  let D := exceptionalIdeal I
  let R := schemePullbackClassHom D.subschemeι
  let L := sheafDual (canonicalBundle s)
  letI : IsIntegral Y := vy.toIsVariety.toIsIntegral
  letI : IsProper s := isProper_of_isProjectiveMorphism s vy.isProjective
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian s
  letI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace s
  letI : IsNoetherian Y := ⟨⟩
  letI : IsNormal Y := isNormal_of_isRegular Y (isRegular_of_smooth_over_field s)
  letI : IsProper q := isProper_of_isProjectiveMorphism q vx.isProjective
  letI : IsIntegral (blowUp I) := vx.toIsVariety.toIsIntegral
  letI : IsIso f.c := isIso_c_blowUpToBase_of_isNormal I nz
  letI : Stacks.Ample.IsInvertibleModule Y L := PanelG.threefoldAnticanonicalInvertible s dy
  letI cart : IsEffectiveCartierDivisor D := Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal I
  let H := schemePullbackClassHom f (pointLineClass L)
  let E := picardClass D
  change IsNef k (D.subschemeι ≫ q) (picardRep (R H)) →
    IsNef k (D.subschemeι ≫ q) (picardRep (-(R E))) → ResidualNef q H E
  intro h e r lower
  let c := H - (r : ℤ) • E
  let M := picardRep c
  letI inv : Stacks.Ample.IsInvertibleModule (blowUp I) M := isInvertible_picardRep c
  have cls : pointLineClass M = c := picardClass_picardRep c
  have rank : 2 ≤ Module.finrank k (globalSectionsOverField k q M) := by
    have count : sections q c = (Module.finrank k (globalSectionsOverField k q M) : ℤ) :=
      (congrArg (sections q) cls.symm).trans (sections_global q M inv)
    change 2 ≤ sections q c at lower
    rw [count] at lower
    exact_mod_cast lower
  letI : Nontrivial (globalSectionsOverField k q M) := sections_nontrivial k _ rank
  obtain ⟨u,hu⟩ := exists_ne (0 : globalSectionsOverField k q M)
  refine Movable.nef_away_from_fixed q dx amp M u hu D.support ?_ ?_
  · intro P hP dim out
    have image := image_off_exceptional s I P.subschemeι dim (by rw [P.range_subschemeι]; exact out)
    letI : IsEffectiveCartierDivisor (D^r) := Stacks.Divisors.isEffectiveCartierDivisor_pow cart r
    obtain ⟨em⟩ := residual_iso f D L r M cls
    exact residual_meets_surface s dy vol f (D^r) M em rank P.subschemeι image
  · intro J intJ dJ inside
    refine on_support q D M ?_ J dJ inside
    change IsNef k (D.subschemeι ≫ q) (picardRep (R (pointLineClass M)))
    have eq : R (pointLineClass M) = R H + (r : ℤ) • (-(R E)) := by
      rw [cls]
      dsimp only [c]
      rw [map_sub,map_zsmul,smul_neg,sub_eq_add_neg]
    rw [eq]
    exact nef_sum_multiple (D.subschemeι ≫ q) (R H) (-(R E)) h e r

end FanoThreefolds.PanelE.GenusBound.Conic
