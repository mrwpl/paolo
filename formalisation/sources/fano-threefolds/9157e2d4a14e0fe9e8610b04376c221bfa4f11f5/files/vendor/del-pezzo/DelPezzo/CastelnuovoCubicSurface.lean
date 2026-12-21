import DelPezzo.CastelnuovoAnticanonicalRestriction
import DelPezzo.CastelnuovoCubicMember
import MMP.AlgebraicGeometry.Intersection.Surface.Symmetry
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeFactorization
import StacksFrontier.AlgebraicGeometry.FiniteTrivialize.TargetCover
import StacksFrontier.AlgebraicGeometry.ClosedSupportFiniteness.Basic

open CategoryTheory AlgebraicGeometry TopologicalSpace
open MMP.Mori (Divisor)
open Stacks.AlgebraicGeometry.ProjBaseChange (polynomialComparison)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.AmpleProjectiveImmersion (projectiveSpaceTwistingSheaf)
open Stacks.ProjectiveSpaceModuli (projectiveSpaceCoordSection)

universe u

namespace DelPezzo

/-- The zero ideal of the canonical section of the divisorial sheaf of a Cartier prime
is its actual closed-subscheme ideal. Thus the statement also controls nonreduced tests. -/
theorem zeroScheme_divisorialSheafOneSection_prime {X : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] (R : MMP.Mori.PrimeDivisor X)
    (hc : Stacks.Divisors.IsEffectiveCartierDivisor R.idealSheaf)
    (hd : Divisor.IsCartier (Finsupp.single R 1 : Divisor X)) :
    let H : Divisor X := Finsupp.single R 1
    letI : Stacks.Ample.IsInvertibleModule X H.divisorialSheaf := hd.isInvertibleModule_divisorialSheaf
    let s : Γ(H.divisorialSheaf, ⊤) := (Divisor.divisorialSheafOneSection (Finsupp.single_nonneg.mpr zero_le_one : 0 ≤ H)).eval
      (Opposite.op ⊤)
    zeroScheme X H.divisorialSheaf s = R.idealSheaf := by
  classical
  let H : Divisor X := Finsupp.single R 1
  let hp : 0 ≤ H := Finsupp.single_nonneg.mpr zero_le_one
  let s : Γ(H.divisorialSheaf, ⊤) := (Divisor.divisorialSheafOneSection hp).eval (Opposite.op ⊤)
  letI := hd.isInvertibleModule_divisorialSheaf
  change zeroScheme X H.divisorialSheaf s = R.idealSheaf
  have loc (x : X) : ∃ V : X.affineOpens, x ∈ (V : X.Opens) ∧
      (zeroScheme X H.divisorialSheaf s).ideal V = R.idealSheaf.ideal V := by
    obtain ⟨W, hx, f, φ, hf, he, hφ⟩ := MMP.Threefold.Resolution.exists_localEquation_of_isEffectiveCartierDivisor R hc x
    obtain ⟨V, hxV, hVW, ⟨b⟩⟩ := exists_affineOpen_dualBasisOne_of_isInvertible H.divisorialSheaf x hx
    refine ⟨V, hxV, ?_⟩
    rw [zeroScheme_ideal_eq_span_evalAt H.divisorialSheaf s V b, ← R.idealSheaf.map_ideal hVW,
      hf, Ideal.map_span, Set.image_singleton]
    apply MMP.Threefold.Resolution.span_evalAt_eq_span_of_isLocalEquation R hp (V : X.Opens) b
      (X.presheaf.map (homOfLE hVW).op f) φ (he.mono hVW)
    intro Z hZ
    rw [hφ Z (hVW hZ)]
    exact (TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE hVW) _ hZ f).symm
  choose U hU heq using loc
  exact Scheme.IdealSheafData.ext_of_iSup_eq_top U
    (eq_top_iff.2 fun x _ => TopologicalSpace.Opens.mem_iSup.2 ⟨x, hU x⟩) heq

/-- When the Weil zero divisor of σ is a single Cartier prime, vanishing on T gives a
scheme-theoretic factorization of T through that prime, with no reducedness premise. -/
theorem factors_prime_of_pullback_zero {X T : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [IsIntegral X] (D : Divisor X) (r : T ⟶ X)
    (σ : D.divisorialSubmodule ⊤) (hne : σ ≠ 0) (hz : pullbackSectionTop r D.divisorialSheaf σ = 0)
    (R : MMP.Mori.PrimeDivisor X) (hr : D.zeroDivisor σ hne = Finsupp.single R 1)
    (hc : Stacks.Divisors.IsEffectiveCartierDivisor R.idealSheaf)
    (hd : Divisor.IsCartier (Finsupp.single R 1 : Divisor X)) :
    ∃ g : T ⟶ R.idealSheaf.subscheme, g ≫ R.idealSheaf.subschemeι = r := by
  let H : Divisor X := Finsupp.single R 1
  let hp : 0 ≤ H := Finsupp.single_nonneg.mpr zero_le_one
  let s : Γ(H.divisorialSheaf, ⊤) := (Divisor.divisorialSheafOneSection hp).eval (Opposite.op ⊤)
  let f := (Divisor.isUnit_sectionToRationalFunctions hne).unit
  have hD : MMP.Mori.principalDivisor f + D = H := hr
  let e : H.divisorialSheaf ≅ D.divisorialSheaf := Divisor.divisorialSheafMulIso f fun E => by
    rw [← hD, MMP.Mori.DivisorWithCoeffs.coeff_add, MMP.Mori.coeff_principalDivisor]
    exact add_comm _ _
  have hσ : e.hom.app ⊤ s = σ := by
    apply Subtype.ext
    funext Z
    change (f : MMP.Mori.RationalFunctions X) Z.1 * 1 = σ.1 Z
    rw [mul_one]
    rfl
  have hs : pullbackGlobalSections r H.divisorialSheaf s = 0 := by
    refine (pullbackGlobalSections_eq_pullbackSectionTop r H.divisorialSheaf s).trans ?_
    apply Scheme.Modules.hom_app_injective ((Scheme.Modules.pullback r).mapIso e) (Opposite.op ⊤)
    exact ((pullbackSectionTop_naturality r e.hom s).trans
      ((congrArg (pullbackSectionTop r D.divisorialSheaf) hσ).trans hz)).trans
      (map_zero (((Scheme.Modules.pullback r).mapIso e).hom.val.app (Opposite.op ⊤)).hom).symm
  letI := hd.isInvertibleModule_divisorialSheaf
  have h := (pullbackSection_eq_zero_iff_factorsThrough_zeroScheme X H.divisorialSheaf s r).1 hs
  rwa [show zeroScheme X H.divisorialSheaf s = R.idealSheaf from
    zeroScheme_divisorialSheafOneSection_prime R hc hd] at h

/-- Over the spectrum of a field the finite-morphism local trivialization of a line bundle
gives an isomorphism on the entire finite scheme, including finite nonreduced schemes. -/
theorem finiteScheme_invertible_iso_unit {k : Type u} [Field k] {Z : Scheme.{u}}
    (p : Z ⟶ Spec (.of k)) [IsFinite p] (L : Z.Modules)
    [SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.2 L] :
    Nonempty (L ≅ SheafOfModules.unit Z.ringCatSheaf) := by
  obtain ⟨V, hyV, ht⟩ := Stacks.Divisors.exists_isTrivial_restrict_preimage_of_isFinite p L
    (default : Spec (.of k))
  have htop : V = ⊤ := eq_top_iff.mpr fun z _ => by
    change z ∈ V
    exact (Subsingleton.elim z (default : Spec (.of k))).symm ▸ hyV
  have ht' : p ⁻¹ᵁ V = ⊤ := by rw [htop]; ext; simp
  rw [ht'] at ht
  obtain ⟨e⟩ := ht
  let g := (Scheme.topIso Z).symm
  let a := (Scheme.Modules.pullback g.hom).mapIso
      ((Scheme.Modules.restrictFunctorIsoPullback (Scheme.topIso Z).hom).app L) ≪≫
    (Scheme.Modules.pullbackComp g.hom (Scheme.topIso Z).hom).app L ≪≫
    (Scheme.Modules.pullbackCongr (Scheme.topIso Z).inv_hom_id).app L ≪≫ (Scheme.Modules.pullbackId Z).app L
  let b := ((Scheme.Modules.restrictFunctorIsoPullback g.hom).app
      (SheafOfModules.unit (⊤ : Z.Opens).toScheme.ringCatSheaf)).symm ≪≫ Scheme.Modules.restrictUnitIso g.hom
  exact ⟨a.symm ≪≫ (Scheme.Modules.pullback g.hom).mapIso e ≪≫ b⟩

/-- A degree-two closed subscheme imposes at most two independent conditions on actual
sections of an invertible sheaf, including when its coordinate algebra has nilpotents. -/
theorem exists_nonzero_section_vanishing_on_degreeTwo {k : Type u} [Field k]
    {X Z : Scheme.{u}} (p : X ⟶ Spec (.of k)) [IsProper p] (r : Z ⟶ X) [IsClosedImmersion r]
    (h : IsZeroDimensionalOfDegree (r ≫ p) 2) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hsize : letI : Module k Γ(L, ⊤) := Module.compHom _ (baseRingMap p); 2 < Module.finrank k Γ(L, ⊤)) :
    ∃ σ : Γ(L, ⊤), σ ≠ 0 ∧ pullbackSectionTop r L σ = 0 := by
  let q := r ≫ p
  let M := (Scheme.Modules.pullback r).obj L
  letI : IsFinite q := isFinite_of_isProper_of_topologicalKrullDim_le_zero q h.1
  letI : Module k Γ(L, ⊤) := Module.compHom _ (baseRingMap p)
  letI : Module k Γ(M, ⊤) := Module.compHom _ (baseRingMap q)
  letI : Module.Finite k Γ(L, ⊤) := moduleFinite_sections_of_isProper p L
  letI : Module.Finite k Γ(M, ⊤) := moduleFinite_sections_of_isProper q M
  obtain ⟨e⟩ := finiteScheme_invertible_iso_unit q M
  let F := SheafOfModules.evaluation Z.ringCatSheaf (Opposite.op (⊤ : Z.Opens)) ⋙
    ModuleCat.restrictScalars (baseRingMap q)
  have hZ : Module.finrank k Γ(M, ⊤) = 2 := (F.mapIso e).toLinearEquiv.finrank_eq.trans h.2
  let l : Γ(L, ⊤) →ₗ[k] Γ(M, ⊤) := {
    toFun := pullbackSectionTop r L
    map_add' := pullbackSectionTop_add r L
    map_smul' := fun c s => by
      have hs := pullbackSectionTop_smul r L (baseRingMap p c) s
      rw [baseRingMap_comp q p r rfl c] at hs
      exact hs }
  obtain ⟨a, ha, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt
    (f := l) (show Module.finrank k Γ(M, ⊤) < Module.finrank k Γ(L, ⊤) by rw [hZ]; exact hsize))
  exact ⟨a, hne, ha⟩

private theorem surjective_section_pullback_iso {X Z : Scheme.{u}} (r : Z ⟶ X)
    {L M : X.Modules} (e : L ≅ M) (h : Function.Surjective (pullbackSectionTop r L)) :
    Function.Surjective (pullbackSectionTop r M) := by
  let ep := (Scheme.Modules.pullback r).mapIso e
  intro y
  obtain ⟨x, hx⟩ := h (ep.inv.val.app (Opposite.op ⊤) y)
  exact ⟨e.hom.val.app (Opposite.op ⊤) x, (pullbackSectionTop_naturality r e.hom x).symm.trans
    ((congrArg (ep.hom.val.app (Opposite.op ⊤)) hx).trans (Scheme.Modules.hom_app_inv_app ep _ y))⟩

private theorem surjective_section_pullback_comp {X Z T : Scheme.{u}} (g : T ⟶ Z) (r : Z ⟶ X)
    (L : X.Modules) (hr : Function.Surjective (pullbackSectionTop r L))
    (hg : Function.Surjective (pullbackSectionTop g ((Scheme.Modules.pullback r).obj L))) :
    Function.Surjective (pullbackSectionTop (g ≫ r) L) := by
  intro y
  let e := (Scheme.Modules.pullbackComp g r).app L
  obtain ⟨a, ha⟩ := hg (e.inv.val.app (Opposite.op ⊤) y)
  obtain ⟨b, rfl⟩ := hr a
  exact ⟨b, Scheme.Modules.inv_app_injective e _ ((pullbackSectionTop_comp g r L b).trans ha)⟩

namespace CastelnuovoSurface

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] (A : CastelnuovoSurface k)
variable [AlgebraicGeometry.IsProjectiveVariety k A.s] [Smooth A.s]
variable [IsLocallyNoetherian A.X] [IsNormal A.X] [CompactSpace A.X]

/-- Riemann--Roch and the actual vanishing of higher cohomology give the number of
sections of the anticanonical bundle on the ample branch. -/
theorem finrank_anticanonical_sections (K : Divisor A.X) (hK : A.IsCanonical K)
    (hamp : HasAmpleAnticanonicalDivisor A.s) :
    (Module.finrank k (A.divisorSections (-K)) : ℤ) = A.divisorPair K K + 1 := by
  let H := -K
  let sm := (MMP.Mori.isSmoothScheme_iff A.s).2 A.surface.2.1
  let c := MMP.Threefold.Resolution.isCartier_of_isSmoothScheme sm H
  letI := c.isInvertibleModule_divisorialSheaf
  letI := Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible A.X H.divisorialSheaf
  letI := Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k A.s
  obtain ⟨K₀, hK₀, c₀, ha₀⟩ := hamp
  have ha := (canonical_representative_ample_iff A.s sm hK₀ hK c₀ c).1 ha₀
  have h1 : Subsingleton (cohomologyOverField k A.s H.divisorialSheaf 1) := by
    simpa only [one_nsmul] using A.h1_anticanonical_multiple H (by simpa [H] using hK) c ha 1
  have h2 := A.divisorial_h2_subsingleton K hK H (by simpa only [H, sub_neg_eq_add] using A.twiceCanonicalSections_subsingleton K hK)
  have hv (i : ℕ) (hi : i ≠ 0) : Subsingleton (cohomologyOverField k A.s H.divisorialSheaf i) := by
    rcases lt_trichotomy i 2 with hlt | rfl | hgt
    · obtain rfl : i = 1 := by omega
      exact h1
    · exact h2
    · exact ModuleCat.subsingleton_of_isZero (isZero_cohomologyOverField_of_topologicalKrullDim_le'
        k A.s H.divisorialSheaf (d := 2) A.surface.2.2.le hgt)
  have eul : A.divisorEuler H = (Module.finrank k (A.divisorSections H) : ℤ) := by
    change eulerCharacteristic k A.s H.divisorialSheaf = _
    rw [eulerCharacteristic_eq_finsum]
    rw [finsum_eq_single _ 0 (fun i hi => by
      letI := hv i hi
      simp only [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero])]
    simp only [pow_zero, one_mul]
    exact_mod_cast (cohomologyOverFieldZeroIsoSections k A.s H.divisorialSheaf).toLinearEquiv.finrank_eq
  obtain ⟨hs, hm⟩ := A.divisorPair_negative_canonical_terms K
  have hr : 2 * (Module.finrank k (A.divisorSections (-K)) : ℤ) =
      A.divisorPair K K - (-A.divisorPair K K) + 2 * 1 := calc
    _ = 2 * A.divisorEuler (-K) := (congrArg (fun z : ℤ => 2*z) eul).symm
    _ = A.divisorPair (-K) (-K) - A.divisorPair (-K) K +
        2 * eulerCharacteristic k A.s (SheafOfModules.unit A.X.ringCatSheaf) := A.two_mul_divisorEuler K hK (-K)
    _ = _ := congrArg₂ (· + ·) (congrArg₂ (· - ·) hs hm)
      (congrArg (fun z : ℤ => 2*z) (A.euler_structure_eq_one K hK))
  linarith only [hr]

/-- On the degree-three residual surface every scheme-theoretic length-two test lies on
an integral anticanonical member. The section vanishes on the entire test scheme. -/
theorem degreeThree_pair_factors_anticanonical_prime (hm : A.IsMinimal) (K : Divisor A.X)
    (hK : A.IsCanonical K) (hd : A.divisorPair K K = 3) (hamp : HasAmpleAnticanonicalDivisor A.s)
    (hn : ¬ A.HasCanonicalNegativeSmoothRationalPrime K) {T : Scheme.{u}} (r : T ⟶ A.X)
    [IsClosedImmersion r] (ht : IsZeroDimensionalOfDegree (r ≫ A.s) 2) :
    ∃ (R : MMP.Mori.PrimeDivisor A.X) (_ : Divisor.LinearlyEquivalent (Finsupp.single R 1 : Divisor A.X) (-K))
      (g : T ⟶ R.idealSheaf.subscheme), g ≫ R.idealSheaf.subschemeι = r := by
  classical
  let sm := (MMP.Mori.isSmoothScheme_iff A.s).2 A.surface.2.1
  let hc := MMP.Threefold.Resolution.isCartier_of_isSmoothScheme sm
  letI := (hc (-K)).isInvertibleModule_divisorialSheaf
  letI : IsIntegral A.X := A.surface.1.toIsVariety.toIsIntegral
  have hdim := A.finrank_anticanonical_sections K hK hamp
  obtain ⟨σ, hnz, hvan⟩ := exists_nonzero_section_vanishing_on_degreeTwo A.s r ht (-K).divisorialSheaf
    (show 2 < Module.finrank k (A.divisorSections (-K)) by omega)
  let Z := (-K).zeroDivisor σ hnz
  have he : 0 ≤ Z := (-K).zeroDivisor_nonneg σ hnz
  have hl : Z.LinearlyEquivalent (-K) := by
    change Divisor.LinearlyEquivalent (MMP.Mori.principalDivisor (Divisor.isUnit_sectionToRationalFunctions hnz).unit + -K) (-K)
    simpa only [zero_add] using
      (Divisor.linearlyEquivalent_principalDivisor_zero (Divisor.isUnit_sectionToRationalFunctions hnz).unit).add
        (Divisor.LinearlyEquivalent.refl (-K))
  have hprime : ∃ R : MMP.Mori.PrimeDivisor A.X, Z = Finsupp.single R 1 := by
    by_contra! h
    exact hn (A.rationalPrime_of_anticanonical_member_not_prime hm K hK (by omega) Z he hl h)
  obtain ⟨R, hR⟩ := hprime
  obtain ⟨g, hg⟩ := factors_prime_of_pullback_zero (-K) r σ hnz hvan R hR
    (MMP.Threefold.Resolution.isEffectiveCartierDivisor_idealSheaf_of_isSmoothScheme sm R) (hc _)
  exact ⟨R, hR ▸ hl, g, hg⟩

/-- All length-two subschemes are separated by the actual anticanonical sections in
the residual degree-three case, by restriction to the integral member containing them. -/
theorem degreeThree_anticanonical_separates_pairs (hm : A.IsMinimal) (K : Divisor A.X)
    (hK : A.IsCanonical K) (hd : A.divisorPair K K = 3) (hamp : HasAmpleAnticanonicalDivisor A.s)
    (hn : ¬ A.HasCanonicalNegativeSmoothRationalPrime K) : SurjectsOnDegreeTwo A.s (-K).divisorialSheaf := by
  intro T r hr ht
  letI := hr
  obtain ⟨R, hR, g, hgr⟩ := A.degreeThree_pair_factors_anticanonical_prime hm K hK hd hamp hn r ht
  let H : Divisor A.X := Finsupp.single R 1
  let j := R.idealSheaf.subschemeι
  let s := j ≫ A.s
  let sm := (MMP.Mori.isSmoothScheme_iff A.s).2 A.surface.2.1
  letI := (MMP.Threefold.Resolution.isCartier_of_isSmoothScheme sm H).isInvertibleModule_divisorialSheaf
  have hC := MMP.Flips.isCurveIn_idealSheaf_of_topologicalKrullDim_eq_two A.surface.1.toIsVariety A.surface.2.2 R
  letI : IsIntegral R.idealSheaf.subscheme := hC.1
  letI : IsCurve k s := (isCurve_iff k s).mpr ⟨{ }, hC.2⟩
  letI : IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ s.appTop) := structureSheaf_global_constants s
  let situation : CohenMacaulayCurveSituation.{u} := { k := k, X := R.idealSheaf.subscheme, f := s, dimension_one := hC.2 }
  obtain ⟨hg, hdeg⟩ := A.anticanonicalPrime_genus_and_degree K hK R hR
  let L := (Scheme.Modules.pullback j).obj H.divisorialSheaf
  have hnum : invertibleCurveDegree k s hC.2.le L = 3 := hdeg.trans hd
  have hs : SurjectsOnDegreeTwo s L := situation.surjectsOnDegreeTwo_of_two_mul_genus_add_one_le L
    (by change 2 * (genus s : ℤ) + 1 ≤ invertibleCurveDegree k s hC.2.le L; rw [hg, hnum]; decide)
  have hj : Function.Surjective (pullbackSectionTop j H.divisorialSheaf) := by
    have hh : Function.Surjective (pullbackGlobalSections j ((0 : ℕ) • H + H).divisorialSheaf) :=
      (A.anticanonicalPrime_section_sequence K hK hamp R hR 0).1
    rw [zero_nsmul, zero_add] at hh
    intro y
    obtain ⟨x,hx⟩ := hh y
    exact ⟨x,(pullbackGlobalSections_eq_pullbackSectionTop j H.divisorialSheaf x).symm.trans hx⟩
  letI : IsClosedImmersion (g ≫ j) := by rw [show g ≫ j = r from hgr]; exact hr
  have hgcl := IsClosedImmersion.of_comp_isClosedImmersion g j
  have htest : IsZeroDimensionalOfDegree (g ≫ s) 2 := by
    change IsZeroDimensionalOfDegree (g ≫ j ≫ A.s) 2
    rw [← Category.assoc, show g ≫ j = r from hgr]
    exact ht
  rw [← hgr]
  exact surjective_section_pullback_iso (g ≫ j) hR.divisorialSheafIso
    (surjective_section_pullback_comp g j H.divisorialSheaf hj (hs T g hgcl htest))

/-- The complete four-dimensional space of actual anticanonical sections gives a
closed immersion into P³ over k on the residual degree-three surface. The homogeneous
ideal of the image is generated by one homogeneous form over the same field. -/
theorem degreeThree_anticanonical_closed_hypersurface (hm : A.IsMinimal) (K : Divisor A.X)
    (hK : A.IsCanonical K) (hd : A.divisorPair K K = 3) (hamp : HasAmpleAnticanonicalDivisor A.s)
    (hn : ¬ A.HasCanonicalNegativeSmoothRationalPrime K) :
    let L := (-K).divisorialSheaf
    letI : Module k Γ(L, ⊤) := Module.compHom _ (baseRingMap A.s)
    let S := Spec (.of k)
    ∃ (b : Module.Basis (Fin 4) k Γ(L, ⊤)) (φ : A.X ⟶ projectiveSpaceOver 3 S)
      (e : (Scheme.Modules.pullback φ).obj (projectiveSpaceTwistingSheaf 3 S) ≅ L)
      (hφ : IsClosedImmersion φ),
      letI : IsClosedImmersion φ := hφ
      φ ≫ Stacks.Tag01VT.projectiveSpaceHom 3 S = A.s ∧
      (∀ a : Fin 4, e.hom.app ⊤ (pullbackGlobalSections φ (projectiveSpaceTwistingSheaf 3 S)
        (projectiveSpaceCoordSection 3 S a)) = b a) ∧
      ∃ (d : ℕ) (F : MvPolynomial (Fin 4) k), F.IsHomogeneous d ∧
        ProjectiveSpectrum.Proj.idealOfClosedSubscheme (polyGrading k 3)
          (φ ≫ (polynomialComparison k 3).iso.hom) = Ideal.span {F} := by
  classical
  let L := (-K).divisorialSheaf
  let S := Spec (.of k)
  let sm := (MMP.Mori.isSmoothScheme_iff A.s).2 A.surface.2.1
  letI := (MMP.Threefold.Resolution.isCartier_of_isSmoothScheme sm (-K)).isInvertibleModule_divisorialSheaf
  letI : IsIntegral A.X := A.surface.1.toIsVariety.toIsIntegral
  letI : IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ A.s.appTop) := structureSheaf_global_constants A.s
  letI : Module k Γ(L, ⊤) := Module.compHom _ (baseRingMap A.s)
  letI : Module.Finite k Γ(L, ⊤) := moduleFinite_sections_of_isProper A.s L
  have hfin : Module.finrank k Γ(L, ⊤) = 4 := by
    have h := A.finrank_anticanonical_sections K hK hamp
    change Module.finrank k (A.divisorSections (-K)) = 4
    omega
  let b := Module.finBasisOfFinrankEq k Γ(L, ⊤) hfin
  have spans (y : Γ(L, ⊤)) : y ∈ Submodule.span k (Set.range fun i : ULift.{u} (Fin 4) => b i.down) :=
    Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨ULift.up i, rfl⟩) (b.mem_span y)
  have hsep := A.degreeThree_anticanonical_separates_pairs hm K hK hd hamp hn
  have generated : Stacks.ProjectiveFromSections.GeneratesStalks (fun a : Fin 4 => b a) := by
    rw [← Stacks.ProjectiveFromSections.generatesStalks_ulift_iff]
    exact generatesStalks_of_span_eq_top A.s L _ spans (generatesStalks_id_of_surjectsOnDegreeTwo A.s L hsep)
  let φ := Stacks.ProjectiveFromSections.toProjectiveSpaceOver (fun a : Fin 4 => b a) generated A.s
  have hφ : φ ≫ Stacks.Tag01VT.projectiveSpaceHom 3 S = A.s :=
    Stacks.ProjectiveFromSections.toProjectiveSpaceOver_fst _ generated A.s
  obtain ⟨e, he⟩ := Stacks.ProjectiveSpaceModuli.exists_iso_pullback_toProjectiveSpaceOver
    (fun a : Fin 4 => b a) generated A.s
  letI : IsProper (Stacks.Tag01VT.projectiveSpaceHom 3 S) := projectiveSpaceOver_isProper 3 S
  letI : IsClosedImmersion φ := isClosedImmersion_of_pinned_of_span A.s
    (Stacks.Tag01VT.projectiveSpaceHom 3 S) φ hφ (projectiveSpaceTwistingSheaf 3 S) L e
    (fun a : ULift.{u} (Fin 4) => projectiveSpaceCoordSection 3 S a.down)
    (fun a : ULift.{u} (Fin 4) => b a.down)
    (fun a => by rw [← pullbackGlobalSections_eq_pullbackSectionTop]; exact he a.down) spans hsep
  let j := φ ≫ (polynomialComparison k 3).iso.hom
  letI : IsClosedImmersion j := inferInstanceAs (IsClosedImmersion (φ ≫ (polynomialComparison k 3).iso.hom))
  have hdim : ∀ W ∈ irreducibleComponents A.X, topologicalKrullDim W = 2 := by
    intro W hW
    rw [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] at hW
    subst W
    exact (IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ A.X).isHomeomorph).trans A.surface.2.2
  obtain ⟨d, F, hF, hid⟩ := ProjectiveSpectrum.Proj.projectiveSpace_exists_homogeneous_eq_idealOfClosedSubscheme_of_codimension_one
    k 3 j (PlaneConic.hasNoEmbeddedPoints_of_isIntegral A.X) fun W hW _ hx =>
      ProjectiveSpectrum.Proj.projectiveSpace_codimension_closureSingleton_eq_one k 3 j hx (by rw [hdim W hW]; rfl)
  exact ⟨b, φ, e, inferInstance, hφ, he, d, F, (MvPolynomial.mem_homogeneousSubmodule _ _).1 hF, hid⟩

end CastelnuovoSurface
end DelPezzo
