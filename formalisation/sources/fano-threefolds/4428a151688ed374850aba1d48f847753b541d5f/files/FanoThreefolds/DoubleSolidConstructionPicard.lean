import FanoThreefolds.DoubleSolidConstructionRatios
import FanoThreefolds.DoubleSolidChartTransport
import FanoThreefolds.QuarticAuxiliaryPicard
import StacksFrontier.AlgebraicGeometry.Curves.ProjectiveLineCriterion.ChartEmbedding
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierAffineLocal
import StacksFrontier.AlgebraicGeometry.Divisors.WeilDivisorClass.CanonicalSectionOrder
import StacksFrontier.AlgebraicGeometry.Properties.AmpleAndExtension.TensorPower
import FanoThreefolds.DoubleSolidCanonical

section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open Stacks.ProjectiveFromSections Stacks.ProjectiveSpaceChartRatio
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff X_mem_one coeffToAway
  chartEquiv chartEquiv_apply chartHom_C chartHom_X)
open Stacks.ProjectiveSpace.Cohomology
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)

universe u
attribute [local instance] MvPolynomial.gradedAlgebra FanoThreefolds.doubleSolidTwistInvertible
attribute [local instance] FanoThreefolds.doubleSolidAuxiliaryTwist_invertible FanoThreefolds.doubleSolidCyclicLineInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

namespace FanoThreefolds

private noncomputable abbrev chartOpen (k : Type u) [Field k] (n : ℕ) (i : Fin (n + 1)) : (AlgebraicGeometry.Proj (polyGrading k n)).Opens :=
  Proj.basicOpen (polyGrading k n) (MvPolynomial.X i)

private noncomputable def chartSections (k : Type u) [Field k] (n : ℕ) (i : Fin (n + 1)) :
    MvPolynomial {j : Fin (n + 1) // j ≠ i} k ≃+* Γ(AlgebraicGeometry.Proj (polyGrading k n), chartOpen k n i) :=
  (chartEquiv k n i).trans (Proj.basicOpenIsoAway _ _ (X_mem_one k n i) Nat.one_pos).commRingCatIsoToRingEquiv

private theorem chartSections_C (k : Type u) [Field k] (n : ℕ) (i : Fin (n + 1)) (r : k) :
    chartSections k n i (MvPolynomial.C r) =
      (Proj.awayToSection (polyGrading k n) (MvPolynomial.X i)).hom (coeffToAway k n i r) := by
  change (Proj.awayToSection (polyGrading k n) (MvPolynomial.X i)).hom
    ((chartEquiv k n i) (MvPolynomial.C r)) = _
  rw [chartEquiv_apply, chartHom_C]

private theorem chartSections_X (k : Type u) [Field k] (n : ℕ) (i : Fin (n + 1))
    (v : {j : Fin (n + 1) // j ≠ i}) :
    chartSections k n i (MvPolynomial.X v) =
      (Proj.awayToSection (polyGrading k n) (MvPolynomial.X i)).hom (coordFracAt k n i v.1) := by
  change (Proj.awayToSection (polyGrading k n) (MvPolynomial.X i)).hom
    ((chartEquiv k n i) (MvPolynomial.X v)) = _
  rw [chartEquiv_apply, chartHom_X, coordFracAt_eq_chartCoord]

private def extendVar (i : Fin 4) : Option {j : Fin 4 // j ≠ i} → {j : Fin 5 // j ≠ i.castSucc}
  | none => ⟨Fin.last 4, (Fin.castSucc_ne_last i).symm⟩
  | some j => ⟨j.1.castSucc, fun h => j.2 (Fin.castSucc_injective _ h)⟩

private noncomputable def chartVariables (i : Fin 4) : Option {j : Fin 4 // j ≠ i} ≃ {j : Fin 5 // j ≠ i.castSucc} :=
  Equiv.ofBijective (extendVar i) (by
    constructor
    · rintro (_ | a) (_ | b) h
      · rfl
      · exact False.elim (Fin.castSucc_ne_last b.1 (congrArg Subtype.val h).symm)
      · exact False.elim (Fin.castSucc_ne_last a.1 (congrArg Subtype.val h))
      · exact congrArg some (Subtype.ext (Fin.castSucc_injective _ (congrArg Subtype.val h)))
    · rintro ⟨j, hj⟩
      rcases Fin.eq_castSucc_or_eq_last j with ⟨v, rfl⟩ | rfl
      · exact ⟨some ⟨v, fun e => hj (congrArg Fin.castSucc e)⟩, rfl⟩
      · exact ⟨none, rfl⟩)

private noncomputable def chartAsPolynomial (k : Type u) [Field k] (i : Fin 4) :
    MvPolynomial {j : Fin 5 // j ≠ i.castSucc} k ≃+* Polynomial (Γ(DoubleSolidBase k, doubleSolidStandardOpen k i)) :=
  ((MvPolynomial.renameEquiv k (chartVariables i).symm).toRingEquiv.trans
    (MvPolynomial.optionEquivLeft k {j : Fin 4 // j ≠ i}).toRingEquiv).trans
    (Polynomial.mapEquiv (chartSections k 3 i))

private theorem chartAsPolynomial_C (k : Type u) [Field k] (i : Fin 4) (r : k) :
    chartAsPolynomial k i (MvPolynomial.C r) = Polynomial.C (chartSections k 3 i (MvPolynomial.C r)) := by
  simp [chartAsPolynomial, Polynomial.mapEquiv, MvPolynomial.renameEquiv_apply]

private theorem chartAsPolynomial_X (k : Type u) [Field k] (i : Fin 4) (v : Option {j : Fin 4 // j ≠ i}) :
    chartAsPolynomial k i (MvPolynomial.X (chartVariables i v)) =
      v.elim Polynomial.X (fun w => Polynomial.C (chartSections k 3 i (MvPolynomial.X w))) := by
  cases v <;> simp [chartAsPolynomial, Polynomial.mapEquiv, MvPolynomial.renameEquiv_apply]

variable {k : Type u} [Field k] (F : polyGrading k 3 4)

private theorem chart_preimage (i : Fin 4) :
    doubleSolidAuxiliaryProjectiveMap F ⁻¹ᵁ chartOpen k 4 i.castSucc =
      doubleSolidAuxiliaryBaseMap F ⁻¹ᵁ doubleSolidStandardOpen k i :=
  (PlaneConic.preimage_basicOpen_toPolynomialModel (k := k) (n := 4)
    (doubleSolidAuxiliaryCoordinates F) (doubleSolidAuxiliary_coordinates_generate F)
    (doubleSolidAuxiliaryBaseMap F ≫ projToSpecCoeff k 3) i.castSucc).trans (doubleSolidAuxiliary_coordinate_open F i)

set_option maxHeartbeats 600000 in
/-- On each of the four ambient charts meeting the auxiliary cover, the actual projective
pullback is surjective and its kernel is generated by a nonzerodivisor. -/
theorem doubleSolid_auxiliary_chart_principal (i : Fin 4) :
    let V := chartOpen k 4 i.castSucc
    let j := doubleSolidAuxiliaryProjectiveMap F
    Function.Surjective (j.app V) ∧ ∃ t : Γ(AlgebraicGeometry.Proj (polyGrading k 4), V),
      IsRegular t ∧ RingHom.ker (j.app V).hom = Ideal.span {t} := by
  classical
  intro V j
  let Y := DoubleSolidAuxiliaryCover F
  let p := doubleSolidAuxiliaryBaseMap F
  let s := p ≫ projToSpecCoeff k 3
  let v := doubleSolidAuxiliaryCoordinates F
  let U := doubleSolidStandardOpen k i
  let W := p ⁻¹ᵁ U
  let G := nvCover v i.castSucc
  have gv : G ≤ j ⁻¹ᵁ V := nvCover_le_preimage_basicOpen_toPolynomialModel v (doubleSolidAuxiliary_coordinates_generate F) s _
  have gw : G = W := doubleSolidAuxiliary_coordinate_open F i
  have pw : j ⁻¹ᵁ V = W := chart_preimage F i
  let ρ : Γ(Y, j ⁻¹ᵁ V) ≃+* Γ(Y,W) :=
    RingEquiv.ofBijective (Y.presheaf.map (homOfLE pw.ge).op).hom
      (PlaneConic.bijective_presheaf_map_of_eq pw.symm _)
  let c := chartSections k 4 i.castSucc
  let d := chartAsPolynomial k i
  let η := c.symm.trans d
  let f := Polynomial.eval₂RingHom (p.app U).hom (doubleSolidRestrictedRatio F i (Fin.last 4))
  obtain ⟨coords, a, onto, ker⟩ := doubleSolid_auxiliary_projective_chart F i
  have res (z : Γ(AlgebraicGeometry.Proj (polyGrading k 4),V)) :
      ρ (j.app V z) = resO gw.ge (j.appLE V G gv z) :=
    (ConcreteCategory.congr_hom (j.appLE_map gv (homOfLE gw.ge).op) z).symm
  have rc (r : k) : ρ (j.app V (c (MvPolynomial.C r))) =
      p.app U ((chartSections k 3 i) (MvPolynomial.C r)) := by
    let z := (Scheme.ΓSpecIso (.of k)).inv r
    have e : j.appLE V G gv (c (MvPolynomial.C r)) = s.appLE ⊤ G le_top z :=
      (congrArg (fun y : Γ(AlgebraicGeometry.Proj (polyGrading k 4),V) => j.appLE V G gv y)
        (chartSections_C k 4 i.castSucc r)).trans
        (appLE_coeffToAway_chart v (doubleSolidAuxiliary_coordinates_generate F) s i.castSucc r)
    have base : (projToSpecCoeff k 3).appLE ⊤ U le_top z = chartSections k 3 i (MvPolynomial.C r) :=
      (appLE_coeffToAway_projToSpecCoeff k 3 i le_top r).trans (chartSections_C k 3 i r).symm
    calc
      _ = resO gw.ge (s.appLE ⊤ G le_top z) :=
        (res _).trans (congrArg (fun w : Γ(Y,G) => resO gw.ge w) e)
      _ = s.appLE ⊤ W le_top z := ConcreteCategory.congr_hom (s.appLE_map le_top (homOfLE gw.ge).op) z
      _ = p.app U ((projToSpecCoeff k 3).appLE ⊤ U le_top z) :=
        (ConcreteCategory.congr_hom
          (Scheme.Hom.appLE_comp_appLE p (projToSpecCoeff k 3) ⊤ U W le_top le_rfl) z).symm.trans
          (ConcreteCategory.congr_hom (p.appLE_eq_app (U := U)) _)
      _ = _ := congrArg (fun w : Γ(DoubleSolidBase k,U) => p.app U w) base
  have rx (b : {j : Fin 5 // j ≠ i.castSucc}) :
      ρ (j.app V (c (MvPolynomial.X b))) = doubleSolidRestrictedRatio F i b.1 := by
    have e : j.appLE V G gv (c (MvPolynomial.X b)) = ratio v i.castSucc b.1 :=
      (congrArg (fun y : Γ(AlgebraicGeometry.Proj (polyGrading k 4),V) => j.appLE V G gv y)
        (chartSections_X k 4 i.castSucc b)).trans
        (appLE_coordFracAt_chart v (doubleSolidAuxiliary_coordinates_generate F) s i.castSucc b.1)
    exact (res _).trans (congrArg (fun w : Γ(Y,G) => resO gw.ge w) e)
  have pc : (ρ.toRingHom.comp ((j.app V).hom.comp c.toRingHom)) = f.comp d.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change ρ (j.app V (c (MvPolynomial.C r))) = f (d (MvPolynomial.C r))
      rw [show d (MvPolynomial.C r) = _ from chartAsPolynomial_C k i r, rc]
      exact (Polynomial.eval₂_C (p.app U).hom (doubleSolidRestrictedRatio F i (Fin.last 4))).symm
    · intro b
      obtain ⟨z, rfl⟩ := (chartVariables i).surjective b
      change ρ (j.app V (c (MvPolynomial.X _))) = f (d (MvPolynomial.X _))
      rw [rx, show d (MvPolynomial.X (chartVariables i z)) = _ from chartAsPolynomial_X k i z]
      cases z with
      | none =>
        change doubleSolidRestrictedRatio F i (Fin.last 4) = f Polynomial.X
        exact (Polynomial.eval₂_X (p.app U).hom (doubleSolidRestrictedRatio F i (Fin.last 4))).symm
      | some w =>
        change doubleSolidRestrictedRatio F i w.1.castSucc = f (Polynomial.C (chartSections k 3 i (MvPolynomial.X w)))
        exact (coords w.1).trans
          ((congrArg (fun y : Γ(DoubleSolidBase k,U) => p.app U y) (chartSections_X k 3 i w)).symm.trans
            (Polynomial.eval₂_C (p.app U).hom (doubleSolidRestrictedRatio F i (Fin.last 4))).symm)
  have eval (r : Γ(AlgebraicGeometry.Proj (polyGrading k 4),V)) : ρ (j.app V r) = f (η r) := by
    let b := c.symm r
    have evaluated : ρ ((j.app V).hom (c b)) = f (d b) := DFunLike.congr_fun pc b
    have back : ρ ((j.app V).hom (c b)) = ρ ((j.app V).hom r) :=
      congrArg (fun x : Γ(AlgebraicGeometry.Proj (polyGrading k 4),V) => ρ ((j.app V).hom x))
        (c.apply_symm_apply r)
    exact back.symm.trans evaluated
  let t : Polynomial (Γ(DoubleSolidBase k,U)) := Polynomial.X ^ 4 - Polynomial.C a
  have reg : IsRegular t := (Polynomial.monic_X_pow_sub_C a (show (4 : ℕ) ≠ 0 by decide)).isRegular
  exact doubleSolid_transport_principal_kernel (j.app V).hom f η ρ eval onto t reg ker

private theorem auxiliary_finite (F : polyGrading k 3 4) : IsFinite (doubleSolidAuxiliaryBaseMap F) := by
  letI : IsFinite (doubleSolidAuxiliaryProjection F) := (doubleSolid_auxiliary_projection F).1
  letI : IsFinite (quarticDoubleProjection F) :=
    MMP.Mori.isFinite_cyclicCoverToBase (doubleSolidTwist k (-2)) 2 (doubleSolidQuarticPairing F) (by decide)
  infer_instance

private theorem auxiliary_proper : IsProper (doubleSolidAuxiliaryProjectiveMap F) := by
  letI := auxiliary_finite F
  let j := doubleSolidAuxiliaryProjectiveMap F
  letI : IsProper (j ≫ projToSpecCoeff k 4) := by rw [doubleSolidAuxiliaryProjectiveMap_over]; infer_instance
  exact IsProper.of_comp j (projToSpecCoeff k 4)

private theorem coveredByFirstFour (z : DoubleSolidAuxiliaryCover F) :
    ∃ i : Fin 4, doubleSolidAuxiliaryProjectiveMap F z ∈ chartOpen k 4 i.castSucc := by
  let p := doubleSolidAuxiliaryBaseMap F
  have hc := Stacks.AlgebraicGeometry.ProjPolyChart.iSup_basicOpen_X_eq_top k 3
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1
    (show p z ∈ ⨆ i : Fin 4, doubleSolidStandardOpen k i from hc.symm ▸ Opens.mem_top _)
  refine ⟨i, ?_⟩
  change z ∈ (doubleSolidAuxiliaryProjectiveMap F ⁻¹ᵁ chartOpen k 4 i.castSucc)
  rw [chart_preimage F i]
  exact hi

/-- The auxiliary relative spectrum embeds into ordinary projective four-space
by the four pullback coordinates and its extra root coordinate. -/
theorem doubleSolid_auxiliary_projective_closed : IsClosedImmersion (doubleSolidAuxiliaryProjectiveMap F) := by
  classical
  let Y := DoubleSolidAuxiliaryCover F
  let P := AlgebraicGeometry.Proj (polyGrading k 4)
  let j : Y ⟶ P := doubleSolidAuxiliaryProjectiveMap F
  let p := doubleSolidAuxiliaryBaseMap F
  letI : IsFinite p := auxiliary_finite F
  letI : IsProper j := auxiliary_proper F
  let W : P.Opens := ⟨(Set.range (j : Y → P))ᶜ, j.isClosedMap.isClosed_range.isOpen_compl⟩
  let cover : Option (Fin 4) → P.Opens := fun z => z.elim W (fun i => chartOpen k 4 i.castSucc)
  refine IsZariskiLocalAtTarget.of_iSup_eq_top cover (eq_top_iff.2 fun y _ => ?_) ?_
  · by_cases hy : y ∈ Set.range j
    · obtain ⟨z, rfl⟩ := hy
      obtain ⟨i, hi⟩ := coveredByFirstFour F z
      exact Opens.mem_iSup.2 ⟨some i,hi⟩
    · exact Opens.mem_iSup.2 ⟨none,hy⟩
  · rintro (_ | i)
    · letI : IsEmpty (j ⁻¹ᵁ W).toScheme := ⟨fun x => (x.2 : j x.1 ∉ Set.range j) ⟨x.1,rfl⟩⟩
      change IsClosedImmersion (j ∣_ W)
      infer_instance
    · let V := chartOpen k 4 i.castSucc
      letI : IsAffine V.toScheme := Proj.isAffineOpen_basicOpen _ _ (X_mem_one k 4 i.castSucc) Nat.one_pos
      have aff : IsAffineOpen (j ⁻¹ᵁ V) := (chart_preimage F i).symm ▸
        (Proj.isAffineOpen_basicOpen _ _ (X_mem_one k 3 i) Nat.one_pos).preimage p
      letI : IsAffine (j ⁻¹ᵁ V).toScheme := aff
      change IsClosedImmersion (j ∣_ V)
      apply IsClosedImmersion.of_surjective_of_isAffine
      change Function.Surjective ((j ∣_ V).app ⊤)
      rw [morphismRestrict_app']
      refine PlaneConic.surjective_appLE_congr j (Scheme.Opens.ι_image_top V).symm
        (Scheme.Opens.ι_image_top _).symm le_rfl _ ?_
      rw [← Scheme.Hom.app_eq_appLE]
      exact (doubleSolid_auxiliary_chart_principal F i).1

/-- Its scheme-theoretic image is an actual effective Cartier divisor. -/
theorem doubleSolid_auxiliary_image_cartier :
    Stacks.Divisors.IsEffectiveCartierDivisor (doubleSolidAuxiliaryProjectiveMap F).ker := by
  let j := doubleSolidAuxiliaryProjectiveMap F
  letI : IsClosedImmersion j := doubleSolid_auxiliary_projective_closed F
  apply (Stacks.Divisors.isEffectiveCartierDivisor_iff_affineLocal j.ker).2
  intro x hx
  change x ∈ (j.ker.support : Set (AlgebraicGeometry.Proj (polyGrading k 4))) at hx
  rw [j.support_ker, j.isClosedMap.isClosed_range.closure_eq] at hx
  obtain ⟨z, rfl⟩ := hx
  obtain ⟨i, hi⟩ := coveredByFirstFour F z
  let V := chartOpen k 4 i.castSucc
  let aff : IsAffineOpen V := Proj.isAffineOpen_basicOpen _ _ (X_mem_one k 4 i.castSucc) Nat.one_pos
  obtain ⟨t, reg, generator⟩ := (doubleSolid_auxiliary_chart_principal F i).2
  exact ⟨V,aff,hi,t,reg,Stacks.Divisors.exists_quotient_chart_of_ideal_span j.ker V aff t
    ((j.ker_apply ⟨V,aff⟩).trans generator)⟩

private theorem divisor_nontrivial_on_projectiveFour
    (D : (AlgebraicGeometry.Proj (polyGrading k 4)).IdealSheafData) [Stacks.Divisors.IsEffectiveCartierDivisor D]
    (support : D.supportSet.Nonempty) :
    ¬ Nonempty ((_root_.SheafOfModules.unit (AlgebraicGeometry.Proj (polyGrading k 4)).ringCatSheaf :
      (AlgebraicGeometry.Proj (polyGrading k 4)).Modules) ≅
      Stacks.Divisors.divisorSheaf D) := by
  classical
  let P := AlgebraicGeometry.Proj (polyGrading k 4)
  let L : P.Modules := Stacks.Divisors.invertibleSheaf D
  letI : IsIntegral P := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 4
  letI hL : Stacks.SheafOfModules.IsInvertible P.presheaf P.ringCatIsSheaf L :=
    Stacks.Divisors.isInvertible_invertibleSheaf_picard D
  letI : Stacks.Ample.IsInvertibleModule P L := hL.toAlgebraicGeometry
  letI (x : P.toRingedSpace.carrier) :
      IsLocalRing (Stacks.SheafOfModules.TensorStalkRingedSpace.ringStalk P.toRingedSpace x) := P.isLocalRing x
  rintro ⟨e⟩
  let e' : (_root_.SheafOfModules.unit P.ringCatSheaf : P.Modules) ≅ L := e
  let t := _root_.SheafOfModules.sectionsMap e'.hom (Stacks.SheafOfModules.unitSections P.toRingedSpace)
  let canon : L.val.obj (op (⊤ : P.Opens)) := Stacks.Divisors.canonicalSection D
  have ht (x : P) : x ∈ Stacks.SheafOfModules.nonvanishingLocus (X := P.toRingedSpace) L t :=
    (nonvanishingLocus_iso e' _ x).2
      ((Set.ext_iff.1 (Stacks.SheafOfModules.nonvanishingLocus_unitSections P.toRingedSpace) x).2 trivial)
  obtain ⟨b, hb⟩ := (Stacks.SheafOfModules.bijective_smul_eval_of_le_nonvanishingOpen
    (X := P.toRingedSpace) L t ⊤ (fun x _ => ht x)).2 canon
  have bn : b ≠ 0 := by
    rintro rfl
    have hn : canon ≠ 0 := (Stacks.Divisors.canonicalSections_eval_top D).symm.trans_ne
      (canonicalSections_eval_top_ne_zero D inferInstance)
    exact hn (hb.symm.trans (zero_smul (P.ringCatSheaf.obj.obj (op (⊤ : P.Opens)))
      (t.eval (op ⊤) : L.val.obj (op (⊤ : P.Opens)))))
  obtain ⟨c, hc⟩ := (bijective_coeffToGlobalSections k 4).2 b
  have cn : c ≠ 0 := fun e0 => bn (hc.symm.trans (e0 ▸ map_zero (coeffToGlobalSections k 4)))
  have bu : IsUnit b := hc ▸ (isUnit_iff_ne_zero.2 cn).map (coeffToGlobalSections k 4)
  obtain ⟨x, hx⟩ := support
  have xb : x ∈ P.toRingedSpace.basicOpen b := by
    change x ∈ P.basicOpen b
    rw [P.basicOpen_of_isUnit bu]
    exact Opens.mem_top _
  have xt := (Set.ext_iff.1 (Stacks.SheafOfModules.nonvanishingLocus_sectionsOfTop_eval
    (X := P.toRingedSpace) L t) x).2 (ht x)
  have nv := (Stacks.SheafOfModules.mem_nonvanishingLocus_sectionsOfTop_smul
    (X := P.toRingedSpace) L b (t.eval (op ⊤)) x).2 ⟨xb,xt⟩
  have xc := (congrArg (fun m : L.val.obj (op (⊤ : P.Opens)) =>
    x ∈ Stacks.SheafOfModules.nonvanishingLocus (X := P.toRingedSpace) L
      (Stacks.SheafOfModules.sectionsOfTop L m)) hb).mp nv
  exact ((Set.ext_iff.1 (Stacks.Divisors.nonvanishingLocus_canonicalSections D) x).1 xc) hx

/-- Every nonempty effective Cartier divisor in projective four-space is ample:
its canonical section survives, and its line bundle cannot be the constant twist.
The comparison takes place on polynomial projective space over the original field. -/
theorem projectiveFour_nonemptyCartier_divisorAmple
    (D : (AlgebraicGeometry.Proj (polyGrading k 4)).IdealSheafData) [Stacks.Divisors.IsEffectiveCartierDivisor D]
    (support : D.supportSet.Nonempty) :
    Scheme.Modules.IsAmple _ (Stacks.Divisors.divisorSheaf D) := by
  let P := AlgebraicGeometry.Proj (polyGrading k 4)
  let p := projToSpecCoeff k 4
  let T : ℤ → P.Modules := twistingSheaf (polyGrading k 4)
  let L : P.Modules := Stacks.Divisors.divisorSheaf D
  let cover := Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 4
  letI : IsIntegral P := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 4
  letI (a : ℤ) : Stacks.Ample.IsInvertibleModule P (T a) := (Stacks.PicardUFD.isInvertible_twistingSheaf k 4 a).toAlgebraicGeometry
  let hL : Stacks.SheafOfModules.IsInvertible P.presheaf P.ringCatIsSheaf L := Stacks.Divisors.isInvertible_invertibleSheaf_picard D
  obtain ⟨n, hn⟩ := Stacks.PicardUFD.twistPicardHom_surjective_general k 4 (P.picardClass L hL)
  obtain ⟨e⟩ := (P.picardClass_eq_iff (T n) L (Stacks.PicardUFD.isInvertible_twistingSheaf k 4 n) hL).1 hn
  have nz : n ≠ 0 := by
    rintro rfl
    exact divisor_nontrivial_on_projectiveFour D support
      ⟨(Stacks.AlgebraicGeometry.ProjEulerSequence.twistingSheafZeroIsoUnit (polyGrading k 4)).symm ≪≫ e⟩
  have hp : 0 < n := by
    by_contra! nonpos
    have hn : n < 0 := lt_of_le_of_ne nonpos nz
    let sections : globalSectionsOverField k p (T n) ≅ twistCohomology k 4 n 0 :=
      (cohomologyOverFieldZeroIso k p _).symm ≪≫ cohomologyOverFieldIsoRestrictScalarsCoeffScalar k 4 (T n) 0
    have van : Subsingleton (globalSectionsOverField k p (T n)) :=
      sections.toLinearEquiv.toEquiv.subsingleton_congr.mpr (ModuleCat.subsingleton_of_isZero
        (isZero_twistCohomology k 4 n 0 (by omega)))
    let S : P.Modules ⥤ ModuleCat.{u} k := _root_.SheafOfModules.evaluation P.ringCatSheaf (op (⊤ : P.Opens)) ⋙
      ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appLE ⊤ ⊤ (by simp)).hom
    let ei : globalSectionsOverField k p (T n) ≅ globalSectionsOverField k p L := S.mapIso e
    have hs : Subsingleton (globalSectionsOverField k p L) := ei.toLinearEquiv.toEquiv.subsingleton_congr.mp van
    exact canonicalSections_eval_top_ne_zero D inferInstance (hs.elim _ _)
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = (d : ℤ) := ⟨n.toNat, by omega⟩
  obtain ⟨pow⟩ := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.nonempty_tensorPowModule_iso_twistingSheaf
    (polyGrading k 4) cover (d : ℤ)
  letI := Stacks.Ample.isInvertibleModule_tensorPowModule P (T 1) (d : ℤ)
  have amp := Stacks.AmplePositivePower.isAmple_tensorPowModule_of_isAmple (X := P)
    (T 1) d (by omega) (Stacks.ProjectiveSpace.isAmple_twistingSheaf_one k 4)
  exact Scheme.Modules.isAmple_of_iso (pow ≪≫ e) ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple P _).2 amp)

theorem doubleSolid_auxiliary_image_ample :
    letI := doubleSolid_auxiliary_image_cartier F
    Scheme.Modules.IsAmple _ (Stacks.Divisors.divisorSheaf (doubleSolidAuxiliaryProjectiveMap F).ker) := by
  letI := doubleSolid_auxiliary_image_cartier F
  let j := doubleSolidAuxiliaryProjectiveMap F
  let π := quarticDoubleProjection F
  let q := doubleSolidAuxiliaryProjection F
  letI : IsIntegral (DoubleSolidBase k) := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 3
  letI : Surjective π := MMP.Mori.surjective_cyclicCoverToBase (doubleSolidTwist k (-2)) 2
    (doubleSolidQuarticPairing F) (by decide)
  letI : Surjective q := (doubleSolid_auxiliary_projection F).2.2.1
  obtain ⟨a, _⟩ := π.surjective (Classical.choice (inferInstance : Nonempty (DoubleSolidBase k)))
  obtain ⟨b, _⟩ := q.surjective a
  exact projectiveFour_nonemptyCartier_divisorAmple j.ker ⟨j b,j.range_subset_ker_support ⟨b,rfl⟩⟩

end FanoThreefolds

end

section

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff X_mem_one)
open Stacks.SheafOfModules (pullbackPicardHom)
open Stacks.Picard (schemePullbackClass schemePullbackClass_comp schemePullbackClass_id)

universe u
attribute [local instance] MvPolynomial.gradedAlgebra FanoThreefolds.doubleSolidTwistInvertible
attribute [local instance] FanoThreefolds.doubleSolidPullTwist_invertible FanoThreefolds.doubleSolidAuxiliaryLine_invertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

namespace FanoThreefolds

@[instance_reducible] private noncomputable local instance nativePicardMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

private theorem nontrivial_native_hyperplane {k : Type u} [Field k] (F : polyGrading k 3 4) :
    Nontrivial (Γ(doubleSolidPullTwist (quarticDoubleProjection F) 1, ⊤)) := by
  let i : Fin 4 := 0
  have hi : doubleSolidBaseCoord (k := k) i ≠ 0 :=
    Stacks.ProjectiveSpace.Cohomology.degreeSection_ne_zero k 3 1
      ⟨MvPolynomial.X i, X_mem_one k 3 i⟩ (MvPolynomial.X_ne_zero i)
  let p := projToSpecCoeff k 3
  let π := quarticDoubleProjection F
  let H := doubleSolidPullTwist π 1
  letI : Nontrivial (globalSectionsOverField k p (doubleSolidTwist k 1)) :=
    ⟨⟨(show globalSectionsOverField k p (doubleSolidTwist k 1) from doubleSolidBaseCoord (k := k) i), 0, hi⟩⟩
  letI : Nontrivial (cohomologyOverField k p (doubleSolidTwist k 1) 0) :=
    (cohomologyOverFieldZeroIso k p _).toLinearEquiv.toEquiv.nontrivial
  obtain ⟨e⟩ := doubleSolid_twist_cohomology F 1 0
  letI : Nontrivial (cohomologyOverField k (π ≫ p) H 0) := e.toEquiv.nontrivial
  exact (cohomologyOverFieldZeroIso k (π ≫ p) H).symm.toLinearEquiv.toEquiv.nontrivial

/-- Pullback to the auxiliary fourth-root cover is faithful on integral Picard classes. -/
theorem doubleSolid_auxiliary_picard_injective {k : Type u} [Field k] [CharZero k]
    (F : polyGrading k 3 4) (hF : F.val ≠ 0) (smooth : IsSmoothQuarticBranch F) :
    Function.Injective (pullbackPicardHom (doubleSolidAuxiliaryProjection F)) := by
  classical
  let X := QuarticDoubleCover F
  let π := quarticDoubleProjection F
  let q := doubleSolidAuxiliaryProjection F
  let s := π ≫ projToSpecCoeff k 3
  obtain ⟨proj, _, integral, _, _⟩ := doubleSolid_cover_geometry F hF smooth
  letI : IsProjectiveVariety k s := proj
  letI : IsIntegral X := integral
  let H := doubleSolidPullTwist π 1
  let N := doubleSolidPullTwist π (-1)
  letI : Stacks.Ample.IsInvertibleModule X H := doubleSolidPullTwist_invertible π 1
  letI : Stacks.Ample.IsInvertibleModule X N := doubleSolidPullTwist_invertible π (-1)
  letI : Nontrivial (Γ(H, ⊤)) := nontrivial_native_hyperplane F
  obtain ⟨a, ha⟩ := exists_ne (0 : Γ(H, ⊤))
  let v := Stacks.SheafOfModules.sectionsOfTop H a
  let φ : (𝟙_ X.Modules) ⟶ H := H.unitHomEquiv.symm v
  letI : Mono φ := isRegularSection_of_eval_top_ne_zero H v
    ((Stacks.SheafOfModules.sectionsOfTop_eval_top H a).trans_ne ha)
  let T : X.Modules ⥤ X.Modules := (Stacks.SheafOfModules.Tensor.sheafTensor X.sheaf).flip.obj N
  letI : T.IsEquivalence := Stacks.RelativeVeryAmple.isEquivalence_tensorRightFunctor_of_isInvertibleModule X N
  letI : T.PreservesMonomorphisms := by infer_instance
  letI : Mono (T.map φ) := Functor.map_mono T φ
  let mult : H ⊗ N ≅ doubleCoverStructure X :=
    doubleSolidPullTwistProduct π 1 (-1) 0 (by decide) ≪≫ doubleSolidPullTwistZero π
  let sourceIso : T.obj (𝟙_ X.Modules) ≅ N := λ_ N
  let targetIso : T.obj H ≅ doubleCoverStructure X := mult
  let middle : T.obj (𝟙_ X.Modules) ⟶ T.obj H := T.map φ
  have hm : Mono middle := Functor.map_mono T φ
  let incl : N ⟶ doubleCoverStructure X := sourceIso.inv ≫ middle ≫ targetIso.hom
  letI : Mono incl := mono_comp' (g := sourceIso.inv) (f := middle ≫ targetIso.hom)
    (inferInstance : Mono sourceIso.inv)
    (mono_comp' (g := middle) (f := targetIso.hom) hm (inferInstance : Mono targetIso.hom))
  obtain ⟨_, _, _, ⟨split⟩⟩ := doubleSolid_auxiliary_projection F
  exact doubleSolid_picardPullback_injective_of_split s q N incl split

/-- Restricting Picard classes to an ample Cartier image of a closed immersion into
ordinary four-space extends each line on its actual source. -/
theorem doubleSolid_picard_surjective_of_ample_image {k : Type u} [Field k] {Y : Scheme.{u}}
    (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 4)) [IsClosedImmersion j]
    [Stacks.Divisors.IsEffectiveCartierDivisor j.ker]
    (ample : Scheme.Modules.IsAmple _ (Stacks.Divisors.divisorSheaf j.ker)) :
    Function.Surjective (pullbackPicardHom j) := by
  let D := j.ker
  have eq : D.subschemeι.ker = j.ker := D.ker_subschemeι
  let g := IsClosedImmersion.lift D.subschemeι j eq.le
  letI : IsIso g := IsClosedImmersion.isIso_lift D.subschemeι j eq
  let e := asIso g
  have tri : e.hom ≫ D.subschemeι = j := IsClosedImmersion.lift_fac _ _ _
  intro c
  obtain ⟨b, hb⟩ := projectiveFour_ampleCartier_picardSurjective D ample (schemePullbackClass e.inv c)
  refine ⟨b, ?_⟩
  rw [← schemePullbackClass_eq_pullbackPicardHom, ← tri, ← schemePullbackClass_comp, hb,
    schemePullbackClass_comp, e.hom_inv_id, schemePullbackClass_id]

theorem doubleSolid_picard_generates_of_auxiliary_pullback {k : Type u} [Field k] [CharZero k]
    (F : polyGrading k 3 4) (hF : F.val ≠ 0) (smooth : IsSmoothQuarticBranch F)
    (onto : Function.Surjective (pullbackPicardHom (doubleSolidAuxiliaryProjectiveMap F))) :
    ∃ h : Stacks.SheafOfModules.IsInvertible (QuarticDoubleCover F).presheaf (QuarticDoubleCover F).ringCatIsSheaf
        (doubleSolidPullTwist (quarticDoubleProjection F) 1),
      Function.Surjective (zmultiplesHom _ ((QuarticDoubleCover F).picardClass _ h)) := by
  let X := QuarticDoubleCover F
  let Y := DoubleSolidAuxiliaryCover F
  let q := doubleSolidAuxiliaryProjection F
  let π := quarticDoubleProjection F
  let j := doubleSolidAuxiliaryProjectiveMap F
  let H := doubleSolidPullTwist π 1
  let h : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 (doubleSolidPullTwist_invertible π 1)
  let h' : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf (restrictedTwist j 1) := by
    letI := (Stacks.PicardUFD.isInvertible_twistingSheaf k 4 1).toAlgebraicGeometry
    exact (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2
      (AlgebraicGeometry.isInvertible_pullbackObj j _)
  obtain ⟨b⟩ := doubleSolidAuxiliaryProjectiveMap_hyperplane F
  have comp : Y.picardClass (restrictedTwist j 1) h' = pullbackPicardHom q (X.picardClass H h) := by
    refine Eq.trans ?_ (Stacks.SheafOfModules.pullbackPicardHom_picardClass q H h).symm
    let eq : restrictedTwist j 1 ≅ (Scheme.Modules.pullback q).obj H :=
      b ≪≫ (Scheme.Modules.pullbackComp q π).symm.app _
    exact (Y.picardClass_eq_iff _ _ _ _).2 ⟨eq⟩
  refine ⟨h, fun c => ?_⟩
  obtain ⟨n, hn⟩ := (surjective_restrictedHyperplane_iff_surjective_pullbackPicardHom j h').2 onto
    (pullbackPicardHom q c)
  refine ⟨n, doubleSolid_auxiliary_picard_injective F hF smooth ?_⟩
  change pullbackPicardHom q (n • X.picardClass H h) = _
  exact (map_zsmul (pullbackPicardHom q) n (X.picardClass H h)).trans
    ((congrArg (fun a : Y.picardGroup => n • a) comp.symm).trans hn)

/-- The actual restricted hyperplane generates the integral Picard group of the
smooth quartic double cover over its field of definition. -/
theorem doubleSolid_cover_picard_generates {k : Type u} [Field k] [CharZero k]
    (F : polyGrading k 3 4) (hF : F.val ≠ 0) (smooth : IsSmoothQuarticBranch F) :
    ∃ h : Stacks.SheafOfModules.IsInvertible (QuarticDoubleCover F).presheaf (QuarticDoubleCover F).ringCatIsSheaf
        (doubleSolidPullTwist (quarticDoubleProjection F) 1),
      Function.Surjective (zmultiplesHom _ ((QuarticDoubleCover F).picardClass _ h)) := by
  let j := doubleSolidAuxiliaryProjectiveMap F
  letI : IsClosedImmersion j := doubleSolid_auxiliary_projective_closed F
  letI : Stacks.Divisors.IsEffectiveCartierDivisor j.ker := doubleSolid_auxiliary_image_cartier F
  exact doubleSolid_picard_generates_of_auxiliary_pullback F hF smooth
    (doubleSolid_picard_surjective_of_ample_image j (doubleSolid_auxiliary_image_ample F))

end FanoThreefolds

end

