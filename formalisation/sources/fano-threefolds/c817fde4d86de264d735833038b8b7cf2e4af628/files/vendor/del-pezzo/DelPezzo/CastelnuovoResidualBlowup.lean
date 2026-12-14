import DelPezzo.CastelnuovoAnticanonicalMembers
import DelPezzo.CastelnuovoPencil
import DelPezzo.ContractionBlowupSquare
import MMP.AlgebraicGeometry.Divisor.Canonical.Compatible
import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Boundedness.BlowUpFirstCohomology
import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.CohomologyModelBridge

open CategoryTheory AlgebraicGeometry TopologicalSpace
open MMP.Mori (Divisor)

universe u

namespace DelPezzo

section Blowup

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- Blowing up a closed point preserves the vanishing of the actual first structure-sheaf
cohomology. The cohomology-model bridge compares the additive carriers on both surfaces. -/
theorem structureSheafH1_ascends_pointBlowup (A : CastelnuovoSurface k) (p : A.X)
    (hp : IsClosed ({p} : Set A.X)) :
    let I := Scheme.IdealSheafData.vanishingIdeal (⟨{p}, hp⟩ : Closeds A.X)
    Subsingleton (cohomologyOverField k (blowUpToBase I ≫ A.s)
      (SheafOfModules.unit (blowUp I).ringCatSheaf) 1) := by
  letI : AlgebraicGeometry.IsProjectiveVariety k A.s := A.surface.1
  letI : Smooth A.s := A.surface.2.1
  letI : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.s
  let I := Scheme.IdealSheafData.vanishingIdeal (⟨{p}, hp⟩ : Closeds A.X)
  apply (subsingleton_firstCohomologyAsBaseModule_iff (blowUp I) (blowUpToBase I ≫ A.s)).mpr
  apply isZeroFirstStructureSheafCohomology_blowUp_of_isRegularLocalRing p hp
    (isRegular_of_smooth_over_field A.s |>.isRegularLocalRing_stalk p)
    (MMP.Mori.SurfaceAux.ringKrullDim_stalk_eq_two A.s A.surface.1.toIsVariety A.surface.2.2 p hp)
  exact (subsingleton_firstCohomologyAsBaseModule_iff A.X A.s).mp A.h1

end Blowup

section Transform

variable {k : Type u} [Field k] {X Y : Scheme.{u}}
variable [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian Y] [IsNormal Y]
variable [CompactSpace X] [CompactSpace Y]

/-- Pushing forward by a proper birational map of normal varieties preserves linear
equivalence. The unit on the target is reconstructed in the common function field. -/
theorem transformDivisor_linearlyEquivalent (sY : Y ⟶ Spec (.of k)) (f : X ⟶ Y)
    (hY : MMP.Mori.IsNormalVariety k sY) (hX : MMP.Mori.IsNormalVariety k (f ≫ sY))
    [IsProper f] (hf : MMP.Mori.IsBirationalMorphism f) {D D' : Divisor X}
    (h : D.LinearlyEquivalent D') :
    Divisor.LinearlyEquivalent (MMP.Mori.RationalMap.transformDivisor f.toRationalMap D)
      (MMP.Mori.RationalMap.transformDivisor f.toRationalMap D') := by
  classical
  letI : IsIntegral X := hX.1.toIsIntegral
  letI : IsIntegral Y := hY.1.toIsIntegral
  letI : IsDominant f := hf.isDominant
  obtain ⟨w, hw⟩ := h
  let z := MMP.Mori.pointComponent (genericPoint X)
  let ev : MMP.Mori.RationalFunctions X →+* X.functionField :=
    (MMP.Positivity.componentToFunctionField z).hom.comp (Pi.evalRingHom _ z)
  let e := RingEquiv.ofBijective (AlgebraicGeometry.functionFieldMap f) hf.functionFieldMap_bijective
  let g := e.symm (ev (w : MMP.Mori.RationalFunctions X))
  let incl : Y.functionField →+* MMP.Mori.RationalFunctions Y :=
    RingHom.pi fun c => MMP.Positivity.functionFieldToComponent c
  let r := incl.comp (e.symm.toRingHom.comp ev)
  let v : (MMP.Mori.RationalFunctions Y)ˣ := Units.map r.toMonoidHom w
  have hg : AlgebraicGeometry.functionFieldMap f g = ev (w : MMP.Mori.RationalFunctions X) := e.apply_symm_apply _
  refine ⟨v, Finsupp.ext fun P => ?_⟩
  obtain ⟨Q, hPQ, hIso, htr⟩ :=
    MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply hY hX hf P
  letI : IsIso (f.stalkMap Q.genericPoint) := hIso
  haveI := MMP.Positivity.subsingleton_irreducibleComponents X
  have hQ : (MMP.Positivity.componentToFunctionField Q.component).hom
      ((w : MMP.Mori.RationalFunctions X) Q.component) = ev w := by
    change (MMP.Positivity.componentToFunctionField Q.component).hom (w.val Q.component) =
      (MMP.Positivity.componentToFunctionField z).hom (w.val z)
    rw [Subsingleton.elim Q.component z]
  have huv : Q.ord w = P.ord v := by
    rw [MMP.Positivity.ord_eq_ord_componentToFunctionField,
      MMP.Positivity.ord_eq_ord_componentToFunctionField, hQ]
    change X.ord (ev w) Q.genericPoint = Y.ord
      ((MMP.Positivity.componentToFunctionField P.component).hom
        (MMP.Positivity.functionFieldToComponent P.component g)) P.genericPoint
    rw [MMP.Positivity.componentToFunctionField_functionFieldToComponent, ← hg]
    exact MMP.Positivity.ord_functionFieldMap_of_isIso f Q P hPQ g
  have hcoeff := congrArg (fun T : Divisor X => T.coeff Q) hw
  rw [MMP.Mori.DivisorWithCoeffs.coeff_sub, MMP.Mori.coeff_principalDivisor] at hcoeff
  change MMP.Mori.RationalMap.transformDivisor f.toRationalMap D P -
      MMP.Mori.RationalMap.transformDivisor f.toRationalMap D' P =
      (MMP.Mori.principalDivisor v).coeff P
  rw [htr D, htr D', MMP.Mori.coeff_principalDivisor]
  exact hcoeff.trans huv

/-- An effective divisor in the source linear system would push forward to an effective
divisor in the target system. This compares actual global sections over both schemes. -/
theorem divisorialSections_subsingleton_of_birational_pushforward (sY : Y ⟶ Spec (.of k))
    (f : X ⟶ Y) (hY : MMP.Mori.IsNormalVariety k sY) (hX : MMP.Mori.IsNormalVariety k (f ≫ sY))
    [IsProper f] (hf : MMP.Mori.IsBirationalMorphism f) (D : Divisor X)
    (hvan : Subsingleton (Divisor.divisorialSubmodule (MMP.Mori.RationalMap.transformDivisor f.toRationalMap D) ⊤)) :
    Subsingleton (D.divisorialSubmodule ⊤) := by
  classical
  letI : IsIntegral X := hX.1.toIsIntegral
  letI : IsIntegral Y := hY.1.toIsIntegral
  let π := MMP.Mori.RationalMap.transformDivisor (R := ℤ) f.toRationalMap
  have hz (σ : D.divisorialSubmodule ⊤) : σ = 0 := by
    by_contra hn
    let Z := D.zeroDivisor σ hn
    have hlin : Z.LinearlyEquivalent D := by
      simpa only [Z, Divisor.zeroDivisor, zero_add] using
        (Divisor.linearlyEquivalent_principalDivisor_zero (Divisor.isUnit_sectionToRationalFunctions hn).unit).add
          (Divisor.LinearlyEquivalent.refl D)
    have hl : Divisor.LinearlyEquivalent (π Z) (π D) := transformDivisor_linearlyEquivalent sY f hY hX hf hlin
    letI : Subsingleton (Divisor.divisorialSubmodule (π Z) ⊤) :=
      (sections_subsingleton_iff_of_iso hl.divisorialSheafIso).mpr hvan
    have hZ := MMP.Mori.RationalMap.transformDivisor_nonneg f.toRationalMap (D.zeroDivisor_nonneg σ hn)
    obtain ⟨hn₁, _⟩ := zeroDivisor_oneSection (π Z) hZ
    exact hn₁ (@Subsingleton.elim (Divisor.divisorialSubmodule (π Z) ⊤) inferInstance _ _)
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩

end Transform

open MMP.Threefold.Resolution

section BlowupSections

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

/-- The exceptional prime is contracted to a point and consequently has zero Weil pushforward. -/
theorem transformDivisor_exceptional_pointBlowup {Y : Scheme.{u}} (sY : Y ⟶ Spec (.of k))
    (hY : MMP.Mori.IsVariety k sY) [Smooth sY] (hdY : topologicalKrullDim Y = 2)
    {y : Y} (hy : IsClosed ({y} : Set Y))
    (F : MMP.Mori.PrimeDivisor (blowUp (Scheme.IdealSheafData.vanishingIdeal ⟨{y}, hy⟩)))
    (hF : F.idealSheaf = exceptionalIdeal (Scheme.IdealSheafData.vanishingIdeal ⟨{y}, hy⟩)) :
    let f := blowUpToBase (Scheme.IdealSheafData.vanishingIdeal ⟨{y}, hy⟩)
    MMP.Mori.RationalMap.transformDivisor f.toRationalMap (Finsupp.single F (1 : ℤ)) = 0 := by
  classical
  let I := Scheme.IdealSheafData.vanishingIdeal (⟨{y}, hy⟩ : Closeds Y)
  let f := blowUpToBase I
  letI : MMP.Mori.IsVariety k sY := hY
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian sY
  letI : IsNormal Y := isNormal_of_isRegular _ (isRegular_of_smooth_over_field sY)
  obtain ⟨vs, sm, _, pr, bir, _⟩ :=
    isProjective_blowUpToBase_vanishingIdeal_singleton_and_isMinusOneCurve sY hY hdY hy
  letI : MMP.Mori.IsVariety k (f ≫ sY) := vs
  letI : Smooth (f ≫ sY) := sm
  letI : IsLocallyNoetherian (blowUp I) := LocallyOfFiniteType.isLocallyNoetherian (f ≫ sY)
  letI : IsNormal (blowUp I) := isNormal_of_isRegular _ (isRegular_of_smooth_over_field (f ≫ sY))
  letI : IsProjective f := pr
  have hfy : f F.genericPoint = y := by
    apply (mem_support_iff_of_idealSheaf_eq_exceptionalIdeal hy hF F.genericPoint).mp
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact subset_closure rfl
  apply Finsupp.ext
  intro P
  obtain ⟨Q, hm, _, hc⟩ := MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply
    (show MMP.Mori.IsNormalVariety k sY from ⟨hY, inferInstance⟩)
    (show MMP.Mori.IsNormalVariety k (f ≫ sY) from ⟨vs, inferInstance⟩) bir P
  have hne : F ≠ Q := by
    rintro rfl
    have hp := P.coheight_genericPoint
    rw [← hm, hfy, coheight_eq_two_of_isClosed hY hdY hy] at hp
    exact absurd hp (by decide)
  exact (hc (Finsupp.single F (1 : ℤ))).trans (Finsupp.single_eq_of_ne hne.symm)

/-- Bicanonical sections on the blowup vanish if they vanish downstairs. A hypothetical
effective member would push forward to an actual effective member of twice the canonical class. -/
theorem bicanonicalSections_ascend_pointBlowup (A : CastelnuovoSurface k) (p : A.X)
    (hp : IsClosed ({p} : Set A.X)) :
    let I := Scheme.IdealSheafData.vanishingIdeal (⟨{p}, hp⟩ : Closeds A.X)
    Subsingleton ((bicanonicalBundle (blowUpToBase I ≫ A.s)).val.obj (Opposite.op ⊤)) := by
  classical
  letI : AlgebraicGeometry.IsProjectiveVariety k A.s := A.surface.1
  letI : MMP.Mori.IsVariety k A.s := A.surface.1.toIsVariety
  letI : Smooth A.s := A.surface.2.1
  letI : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.s
  letI : IsNormal A.X := isNormal_of_isRegular _ (isRegular_of_smooth_over_field A.s)
  letI : CompactSpace A.X := QuasiCompact.compactSpace_of_compactSpace A.s
  let I := Scheme.IdealSheafData.vanishingIdeal (⟨{p}, hp⟩ : Closeds A.X)
  let f := blowUpToBase I
  let sB := f ≫ A.s
  obtain ⟨varB, smB, _, pr, bir, _, E, hE, _, _⟩ :=
    isProjective_blowUpToBase_vanishingIdeal_singleton_and_isMinusOneCurve A.s A.surface.1.toIsVariety A.surface.2.2 hp
  letI : MMP.Mori.IsVariety k sB := varB
  letI : Smooth sB := smB
  letI : IsProjective f := pr
  letI : IsLocallyNoetherian (blowUp I) := LocallyOfFiniteType.isLocallyNoetherian sB
  letI : IsNormal (blowUp I) := isNormal_of_isRegular _ (isRegular_of_smooth_over_field sB)
  letI : CompactSpace (blowUp I) := compactSpace_blowUp_singleton A.surface.1.toIsVariety A.surface.2.2 hp
  let hA : MMP.Mori.IsNormalVariety k A.s := ⟨A.surface.1.toIsVariety, inferInstance⟩
  let hB : MMP.Mori.IsNormalVariety k sB := ⟨varB, inferInstance⟩
  let smA := (MMP.Mori.isSmoothScheme_iff A.s).2 A.surface.2.1
  let hsmB := (MMP.Mori.isSmoothScheme_iff sB).2 smB
  obtain ⟨K, hK⟩ := MMP.Mori.exists_isCanonicalDivisor_of_isSmoothScheme A.s smA A.surface.2.2
  let cK := isCartier_of_isSmoothScheme smA K
  let hsupp := blowUpToBase_componentGenericPoint_notMem_supp A.surface.1.toIsVariety A.surface.2.2 hp K
  let T := Divisor.pullback (f := f) K cK hsupp
  let F : Divisor (blowUp I) := Finsupp.single E 1
  let KB := T + F
  have hKB : KB.IsCanonicalDivisor sB 2 :=
    isCanonicalDivisor_pullback_add_single_blowUp_singleton A.surface.1.toIsVariety smA A.surface.2.2 hp hE hK
  let π := MMP.Mori.RationalMap.transformDivisor (R := ℤ) f.toRationalMap
  have ht : π T = K := MMP.Positivity.transformDivisor_of_isPullback_divisor hA hB bir
    cK (Divisor.isPullback_pullback cK hsupp)
  have he : π F = 0 := transformDivisor_exceptional_pointBlowup A.s A.surface.1.toIsVariety A.surface.2.2 hp E hE
  have hpush : π ((2 : ℤ) • KB) = K + K := by simp only [two_smul, KB, map_add, ht, he, add_zero]
  apply (bicanonical_sections_iff_twice_canonical sB hsmB KB hKB (isCartier_of_isSmoothScheme hsmB KB)).mpr
  apply divisorialSections_subsingleton_of_birational_pushforward A.s f hA hB bir
  change Subsingleton (Divisor.divisorialSubmodule (π ((2 : ℤ) • KB)) ⊤)
  rw [hpush]
  exact A.twiceCanonicalSections_subsingleton K hK

/-- The actual point blowup as another surface carrying both Castelnuovo vanishings. -/
noncomputable def CastelnuovoSurface.pointBlowup (A : CastelnuovoSurface k) (p : A.X)
    (hp : IsClosed ({p} : Set A.X)) : CastelnuovoSurface k where
  X := blowUp (Scheme.IdealSheafData.vanishingIdeal (⟨{p}, hp⟩ : Closeds A.X))
  s := blowUpToBase (Scheme.IdealSheafData.vanishingIdeal (⟨{p}, hp⟩ : Closeds A.X)) ≫ A.s
  surface := by
    let I := Scheme.IdealSheafData.vanishingIdeal (⟨{p}, hp⟩ : Closeds A.X)
    let f := blowUpToBase I
    letI : AlgebraicGeometry.IsProjectiveVariety k A.s := A.surface.1
    letI : Smooth A.s := A.surface.2.1
    obtain ⟨v, sm, hd, pr, _⟩ := isProjective_blowUpToBase_vanishingIdeal_singleton_and_isMinusOneCurve
      A.s A.surface.1.toIsVariety A.surface.2.2 hp
    letI : IsProjective f := pr
    letI : AlgebraicGeometry.IsVariety k (f ≫ A.s) := v
    have ha : HasAmpleInvertibleSheaf (Spec (.of k)) :=
      (hasAmpleInvertibleSheaf_iff _).mpr (Stacks.HProjective.exists_isAmple_of_isAffine _)
    have hbase : IsProjective A.s := (AlgebraicGeometry.isProjectiveVariety_iff_isProjective k A.s).1 A.surface.1
    exact ⟨(AlgebraicGeometry.isProjectiveVariety_iff_isProjective k (f ≫ A.s)).2
      (isProjective_comp_of_hasAmpleInvertibleSheaf f A.s ha hbase pr), sm, hd⟩
  h1 := structureSheafH1_ascends_pointBlowup A p hp
  p2 := bicanonicalSections_ascend_pointBlowup A p hp

end BlowupSections

section Components

variable {k : Type u} [Field k] [IsAlgClosed k] {Y : Scheme.{u}}
variable (sY : Y ⟶ Spec (.of k)) (hY : MMP.Mori.IsVariety k sY) [Smooth sY]
variable (hdY : topologicalKrullDim Y = 2) {y : Y} (hy : IsClosed ({y} : Set Y))

include hY hdY in
/-- Above a prime pushforward there is precisely one horizontal prime with multiplicity one.
The remaining coefficient is the multiplicity of the exceptional prime. -/
theorem eq_single_add_exceptional_of_prime_pushforward
    (F : MMP.Mori.PrimeDivisor (blowUp (Scheme.IdealSheafData.vanishingIdeal ⟨{y}, hy⟩)))
    (hF : F.idealSheaf = exceptionalIdeal (Scheme.IdealSheafData.vanishingIdeal ⟨{y}, hy⟩))
    (Z : Divisor (blowUp (Scheme.IdealSheafData.vanishingIdeal ⟨{y}, hy⟩)))
    (P : MMP.Mori.PrimeDivisor Y)
    (he : MMP.Mori.RationalMap.transformDivisor
      (blowUpToBase (Scheme.IdealSheafData.vanishingIdeal ⟨{y}, hy⟩)).toRationalMap Z = Finsupp.single P 1) :
    ∃ Q : MMP.Mori.PrimeDivisor (blowUp (Scheme.IdealSheafData.vanishingIdeal ⟨{y}, hy⟩)),
      Q ≠ F ∧ Z = Finsupp.single Q 1 + Z F • (Finsupp.single F 1) := by
  classical
  let I := Scheme.IdealSheafData.vanishingIdeal (⟨{y}, hy⟩ : Closeds Y)
  let f := blowUpToBase I
  letI : MMP.Mori.IsVariety k sY := hY
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian sY
  letI : IsNormal Y := isNormal_of_isRegular _ (isRegular_of_smooth_over_field sY)
  obtain ⟨vs, sm, _, pr, bir, _⟩ :=
    isProjective_blowUpToBase_vanishingIdeal_singleton_and_isMinusOneCurve sY hY hdY hy
  letI : MMP.Mori.IsVariety k (f ≫ sY) := vs
  letI : Smooth (f ≫ sY) := sm
  letI : IsLocallyNoetherian (blowUp I) := LocallyOfFiniteType.isLocallyNoetherian (f ≫ sY)
  letI : IsNormal (blowUp I) := isNormal_of_isRegular _ (isRegular_of_smooth_over_field (f ≫ sY))
  letI : IsProjective f := pr
  have varY : MMP.Mori.IsNormalVariety k sY := ⟨hY, inferInstance⟩
  have varX : MMP.Mori.IsNormalVariety k (f ≫ sY) := ⟨vs, inferInstance⟩
  have away (T : MMP.Mori.PrimeDivisor Y) : T.genericPoint ∈ MMP.Mori.biregularLocus f := by
    apply mem_biregularLocus_blowUpToBase_singleton hy
    intro eq
    have hc := T.coheight_genericPoint
    rw [eq, coheight_eq_two_of_isClosed hY hdY hy] at hc
    exact absurd hc (by decide)
  have unique {C C' : MMP.Mori.PrimeDivisor (blowUp I)} {T : MMP.Mori.PrimeDivisor Y}
      (a : f C.genericPoint = T.genericPoint) (b : f C'.genericPoint = T.genericPoint) : C = C' :=
    Option.some.inj ((inverseTransformPrimeDivisor_eq_some_of_map_genericPoint a (by rw [a]; exact away T)).symm.trans
      (inverseTransformPrimeDivisor_eq_some_of_map_genericPoint b (by rw [b]; exact away T)))
  obtain ⟨Q, hm, _, hc⟩ := MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply varY varX bir P
  have hne : Q ≠ F := by
    intro eq
    have hyF : f F.genericPoint = y := by
      apply (mem_support_iff_of_idealSheaf_eq_exceptionalIdeal hy hF F.genericPoint).mp
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
      exact subset_closure rfl
    have hcP := P.coheight_genericPoint
    rw [← hm, eq, hyF, coheight_eq_two_of_isClosed hY hdY hy] at hcP
    exact absurd hcP (by decide)
  have hcoeff : Z Q = 1 := (hc Z).symm.trans (by rw [he, Finsupp.single_eq_same])
  refine ⟨Q, hne, Finsupp.ext fun S => ?_⟩
  by_cases hSF : S = F
  · subst S
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_eq_of_ne hne.symm,
      Finsupp.single_eq_same, zsmul_eq_mul, Int.cast_id, mul_one, zero_add]
  by_cases hSQ : S = Q
  · subst S
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_eq_of_ne hne,
      Finsupp.single_eq_same, smul_zero, add_zero, hcoeff]
  have hyS : f S.genericPoint ≠ y := fun eq => hSF
    (eq_of_genericPoint_mem_support ((mem_support_iff_of_idealSheaf_eq_exceptionalIdeal hy hF S.genericPoint).mpr eq)).symm
  have hV := mem_biregularLocus_blowUpToBase_singleton hy hyS
  have hheight : Order.coheight (f S.genericPoint) = 1 :=
    (MMP.Positivity.coheight_map_of_mem_biregularLocus f hV).trans S.coheight_genericPoint
  let T := AlgebraicGeometry.PrimeDivisor.ofCoheightOne (f S.genericPoint) hheight
  have hT : f S.genericPoint = T.genericPoint :=
    (AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne _ hheight).symm
  have hTP : T ≠ P := by
    rintro rfl
    exact hSQ (unique hT hm)
  obtain ⟨S', hS', _, ha⟩ := MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply varY varX bir T
  have hSS' := unique hT hS'
  have hzero : Z S = 0 := by
    rw [hSS', ← ha Z, he, Finsupp.single_eq_of_ne hTP]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_eq_of_ne hSQ,
    Finsupp.single_eq_of_ne hSF, smul_zero, add_zero, hzero]

end Components

namespace CastelnuovoSurface

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] (B : CastelnuovoSurface k)

/-- Riemann–Roch gives a member of the linear system with a double point at the
chosen centre. Its Euler characteristic is exactly d-2. -/
theorem effective_doublePoint_transform (K T : Divisor B.X) (F : MMP.Mori.PrimeDivisor B.X)
    (d : ℤ) (hK : B.IsCanonical K) (hKform : K = T + Finsupp.single F 1)
    (hd : 4 ≤ d) (htt : B.divisorPair T T = d)
    (het : B.divisorPair (Finsupp.single F 1) T = 0)
    (hee : B.divisorPair (Finsupp.single F 1) (Finsupp.single F 1) = -1)
    (hcomp : Subsingleton (B.divisorSections (K - (-T - (2 : ℤ) • Finsupp.single F 1)))) :
    letI : AlgebraicGeometry.IsProjectiveVariety k B.s := B.surface.1
    letI : Smooth B.s := B.surface.2.1
    letI : IsLocallyNoetherian B.X := LocallyOfFiniteType.isLocallyNoetherian B.s
    letI : IsNormal B.X := isNormal_of_isRegular _ (isRegular_of_smooth_over_field B.s)
    letI : CompactSpace B.X := QuasiCompact.compactSpace_of_compactSpace B.s
    ∃ Z : Divisor B.X, 0 ≤ Z ∧ Z.LinearlyEquivalent (-T - (2 : ℤ) • Finsupp.single F 1) := by
  letI : AlgebraicGeometry.IsProjectiveVariety k B.s := B.surface.1
  letI : Smooth B.s := B.surface.2.1
  letI : IsLocallyNoetherian B.X := LocallyOfFiniteType.isLocallyNoetherian B.s
  letI : IsNormal B.X := isNormal_of_isRegular _ (isRegular_of_smooth_over_field B.s)
  letI : CompactSpace B.X := QuasiCompact.compactSpace_of_compactSpace B.s
  letI := Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k B.s
  let E : Divisor B.X := Finsupp.single F 1
  let W := -T - (2 : ℤ) • E
  apply B.exists_effective_member_of_euler_pos K hK W _ hcomp
  have exp (L : Divisor B.X) : B.divisorPair W L = -B.divisorPair T L - 2 * B.divisorPair E L := by
    change B.divisorPairLeftHom L (-T - (2 : ℤ) • E) = _
    rw [map_sub, map_neg, map_zsmul, smul_eq_mul] <;> rfl
  have hte : B.divisorPair T E = 0 := (B.divisorPair_comm T E).trans het
  have hwt : B.divisorPair W T = -d := by rw [exp, htt, het]; ring
  have hwe : B.divisorPair W E = 2 := by rw [exp, hte, hee]; norm_num
  have htw : B.divisorPair T W = -d := (B.divisorPair_comm T W).trans hwt
  have hew : B.divisorPair E W = 2 := (B.divisorPair_comm E W).trans hwe
  have hww : B.divisorPair W W = d - 4 := by rw [exp, htw, hew]; ring
  have hwk : B.divisorPair W K = 2 - d := by
    rw [B.divisorPair_comm W K, hKform]
    change B.divisorPairLeftHom W (T + E) = _
    rw [map_add]
    change B.divisorPair T W + B.divisorPair E W = _
    rw [htw, hew]
    ring
  have rr := B.two_mul_divisorEuler K hK W
  rw [hww, hwk, B.euler_structure_eq_one K hK] at rr
  omega

/-- The double-point transform has arithmetic genus zero. An additional exceptional
component would make the arithmetic genus of its horizontal prime strictly negative. -/
theorem rationalPrime_of_doublePoint_transform (K T : Divisor B.X) (F Q : MMP.Mori.PrimeDivisor B.X)
    (d n : ℤ) (hK : B.IsCanonical K) (hKform : K = T + Finsupp.single F 1)
    (hn : 0 ≤ n) (hd : 4 ≤ d) (htt : B.divisorPair T T = d)
    (het : B.divisorPair (Finsupp.single F 1) T = 0)
    (hee : B.divisorPair (Finsupp.single F 1) (Finsupp.single F 1) = -1) :
    letI : AlgebraicGeometry.IsProjectiveVariety k B.s := B.surface.1
    letI : Smooth B.s := B.surface.2.1
    letI : IsLocallyNoetherian B.X := LocallyOfFiniteType.isLocallyNoetherian B.s
    letI : IsNormal B.X := isNormal_of_isRegular _ (isRegular_of_smooth_over_field B.s)
    letI : CompactSpace B.X := QuasiCompact.compactSpace_of_compactSpace B.s
    Divisor.LinearlyEquivalent (Finsupp.single Q 1 + n • Finsupp.single F 1 : Divisor B.X)
      (-T - (2 : ℤ) • Finsupp.single F 1) →
      n = 0 ∧ B.primeDegree K Q < 0 ∧ 0 ≤ B.primeDegree (Finsupp.single Q 1) Q ∧
        MMP.Mori.IsSmoothRationalCurve B.s Q.idealSheaf := by
  letI : AlgebraicGeometry.IsProjectiveVariety k B.s := B.surface.1
  letI : Smooth B.s := B.surface.2.1
  letI : IsLocallyNoetherian B.X := LocallyOfFiniteType.isLocallyNoetherian B.s
  letI : IsNormal B.X := isNormal_of_isRegular _ (isRegular_of_smooth_over_field B.s)
  letI : CompactSpace B.X := QuasiCompact.compactSpace_of_compactSpace B.s
  let E : Divisor B.X := Finsupp.single F 1
  let R : Divisor B.X := Finsupp.single Q 1
  change (R + n • E).LinearlyEquivalent (-T - (2 : ℤ) • E) → _
  intro hl
  have eqn (L : Divisor B.X) : B.divisorPair R L + n * B.divisorPair E L =
      -B.divisorPair T L - 2 * B.divisorPair E L := by
    have h := B.divisorPair_eq_of_linearlyEquivalent hl L
    change B.divisorPairLeftHom L (R + n • E) = B.divisorPairLeftHom L (-T - (2 : ℤ) • E) at h
    change B.divisorPairLeftHom L R + n * B.divisorPairLeftHom L E =
      - B.divisorPairLeftHom L T - 2 * B.divisorPairLeftHom L E
    simpa only [map_add, map_zsmul, map_neg, map_sub, smul_eq_mul] using h
  have hte : B.divisorPair T E = 0 := (B.divisorPair_comm T E).trans het
  change B.divisorPair E T = 0 at het
  change B.divisorPair E E = -1 at hee
  have hrt : B.divisorPair R T = -d := by simpa only [het, htt, mul_zero, add_zero, sub_zero] using eqn T
  have hre : B.divisorPair R E = 2 + n := by
    have h := eqn E
    rw [hte, hee] at h
    linarith
  have htr : B.divisorPair T R = -d := (B.divisorPair_comm T R).trans hrt
  have her : B.divisorPair E R = 2 + n := (B.divisorPair_comm E R).trans hre
  have hrr : B.divisorPair R R = d - 4 - 4 * n - n ^ 2 := by
    have h := eqn R
    rw [htr, her] at h
    nlinarith
  have hrk : B.divisorPair R K = 2 - d + n := by
    rw [B.divisorPair_comm R K, hKform]
    change B.divisorPairLeftHom R (T + E) = _
    rw [map_add]
    change B.divisorPair T R + B.divisorPair E R = _
    rw [htr, her]
    ring
  rw [B.divisorPair_single_eq_primeDegree Q K] at hrk
  change B.divisorPair (Finsupp.single Q 1) R = _ at hrr
  rw [B.divisorPair_single_eq_primeDegree Q R] at hrr
  obtain ⟨adj, rat⟩ := B.prime_adjunction_projectiveLine_iff K hK Q
  have hneg : B.primeDegree K Q + B.primeDegree R Q < 0 := by nlinarith [sq_nonneg n]
  have hsum := adj.mp hneg
  have h0 : n = 0 := by nlinarith [sq_nonneg n]
  refine ⟨h0, by omega, ?_, rat.mp hsum⟩
  change 0 ≤ B.primeDegree R Q
  rw [hrr, h0]
  linarith

/-- When the canonical square is at least four, a birational model over the original
field carries an actual smooth rational prime of nonnegative square. In the primitive
case the model is the blowup of a single closed point and the prime is the double-point
transform of an integral anticanonical member. -/
theorem exists_rationalPrime_model_of_four_le_canonicalSquare (A : CastelnuovoSurface k)
    (hm : A.IsMinimal) (K : Divisor A.X) (hK : A.IsCanonical K)
    (hd : 4 ≤ A.divisorPair K K) :
    ∃ B : CastelnuovoSurface k, Scheme.BirationalOver A.s B.s ∧
      ∃ K' : Divisor B.X, B.IsCanonical K' ∧ B.HasCanonicalNegativeSmoothRationalPrime K' := by
  classical
  by_cases rational : A.HasCanonicalNegativeSmoothRationalPrime K
  · exact ⟨A, Scheme.BirationalOver.refl A.s, K, hK, rational⟩
  letI : AlgebraicGeometry.IsProjectiveVariety k A.s := A.surface.1
  letI : MMP.Mori.IsVariety k A.s := A.surface.1.toIsVariety
  letI : Smooth A.s := A.surface.2.1
  letI : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.s
  letI : IsNormal A.X := isNormal_of_isRegular _ (isRegular_of_smooth_over_field A.s)
  letI : CompactSpace A.X := QuasiCompact.compactSpace_of_compactSpace A.s
  obtain ⟨p, _, hp⟩ := isClosed_univ.exists_closed_singleton (Set.univ_nonempty : (Set.univ : Set A.X).Nonempty)
  let I := Scheme.IdealSheafData.vanishingIdeal (⟨{p}, hp⟩ : Closeds A.X)
  let f := blowUpToBase I
  let B := A.pointBlowup p hp
  letI : AlgebraicGeometry.IsProjectiveVariety k B.s := B.surface.1
  letI : MMP.Mori.IsVariety k B.s := B.surface.1.toIsVariety
  letI : Smooth B.s := B.surface.2.1
  letI : IsLocallyNoetherian B.X := LocallyOfFiniteType.isLocallyNoetherian B.s
  letI : IsNormal B.X := isNormal_of_isRegular _ (isRegular_of_smooth_over_field B.s)
  letI : CompactSpace B.X := QuasiCompact.compactSpace_of_compactSpace B.s
  letI : IsLocallyNoetherian (blowUp I) := ‹IsLocallyNoetherian B.X›
  letI : IsNormal (blowUp I) := ‹IsNormal B.X›
  letI : CompactSpace (blowUp I) := ‹CompactSpace B.X›
  obtain ⟨_, _, _, pr, bir, _, F, hF, hfibre, hminus⟩ :=
    isProjective_blowUpToBase_vanishingIdeal_singleton_and_isMinusOneCurve A.s A.surface.1.toIsVariety A.surface.2.2 hp
  letI : IsProjective f := pr
  letI : IsProper (blowUpToBase (Scheme.IdealSheafData.vanishingIdeal ⟨{p}, hp⟩)) := pr.isProper
  letI : IsProper f := pr.isProper
  letI : IsDominant f := bir.isDominant
  letI : IsIntegral A.X := A.surface.1.toIsVariety.toIsIntegral
  letI : IsIntegral B.X := B.surface.1.toIsVariety.toIsIntegral
  letI : Finite (irreducibleComponents A.X) := by rw [irreducibleComponents_eq_singleton]; infer_instance
  letI : Finite (irreducibleComponents B.X) := by rw [irreducibleComponents_eq_singleton]; infer_instance
  have hbirOver : Scheme.BirationalOver B.s A.s := birationalOver_of_isBirational B.s A.s f
    (MMP.Resolution.Bridges.isBirational_of_isBirationalMorphism bir) rfl
    (Or.inl ⟨pr.isProper.toLocallyOfFiniteType, inferInstance⟩)
  let hA : MMP.Mori.IsNormalVariety k A.s := ⟨A.surface.1.toIsVariety, inferInstance⟩
  let hB : MMP.Mori.IsNormalVariety k B.s := ⟨B.surface.1.toIsVariety, inferInstance⟩
  let smA := (MMP.Mori.isSmoothScheme_iff A.s).2 A.surface.2.1
  let smB := (MMP.Mori.isSmoothScheme_iff B.s).2 B.surface.2.1
  let cK := isCartier_of_isSmoothScheme smA K
  let hsupp := blowUpToBase_componentGenericPoint_notMem_supp A.surface.1.toIsVariety A.surface.2.2 hp K
  let T : Divisor B.X := Divisor.pullback (f := f) K cK hsupp
  let E : Divisor B.X := Finsupp.single F 1
  let cT := isCartier_of_isSmoothScheme smB T
  let cE := isCartier_of_isSmoothScheme smB E
  letI := cK.isInvertibleModule_divisorialSheaf
  letI := cT.isInvertibleModule_divisorialSheaf
  letI := cE.isInvertibleModule_divisorialSheaf
  letI : SheafOfModules.IsInvertible B.X.presheaf B.X.ringCatSheaf.2
      ((Scheme.Modules.pullback f).obj K.divisorialSheaf) :=
    AlgebraicGeometry.isInvertible_pullbackObj f K.divisorialSheaf
  have hKB : B.IsCanonical (T + E) := isCanonicalDivisor_pullback_add_single_blowUp_singleton
    A.surface.1.toIsVariety smA A.surface.2.2 hp hF hK
  have rel := Divisor.isPullback_pullback (f := f) cK hsupp
  let iso : T.divisorialSheaf ≅ (Scheme.Modules.pullback f).obj K.divisorialSheaf :=
    rel.divisorialSheafIso (hBc := cK)
  have tt : B.divisorPair T T = A.divisorPair K K := by
    exact (surfacePair_congr_left B.s B.surface.2.2.le T.divisorialSheaf iso).trans
      ((surfacePair_congr_right B.s B.surface.2.2.le ((Scheme.Modules.pullback f).obj K.divisorialSheaf) iso).trans
        (@surfacePair_pullback_degree_one k _ B.X A.X B.s A.s _ _ _ _ f pr.isProper bir.isDominant
          rfl B.surface.2.2 A.surface.2.2
          (@degreeOver_eq_one_of_birational B.X A.X _ _ f bir bir.isDominant
            pr.isProper.toLocallyOfFiniteType) K.divisorialSheaf K.divisorialSheaf _ _))
  have cntr : (properCurveOfPrime B.s B.surface.2.2 F).IsContractedBy f := by
    intro x hx
    change x ∈ closure ({F.genericPoint} : Set (blowUp I)) at hx
    have hxF : x ∈ F.support := by rwa [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    have hη : F.genericPoint ∈ F.support := by
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
      exact subset_closure rfl
    exact ((mem_support_iff_of_idealSheaf_eq_exceptionalIdeal hp hF x).mp hxF).trans
      ((mem_support_iff_of_idealSheaf_eq_exceptionalIdeal hp hF F.genericPoint).mp hη).symm
  have et : B.divisorPair E T = 0 := by
    change surfacePair B.s B.surface.2.2.le E.divisorialSheaf T.divisorialSheaf = 0
    rw [surfacePair_prime_eq_degree B.s B.surface.2.2.le smB F (properCurveOfPrime B.s B.surface.2.2 F) rfl cE,
      properCurve_degree_iso B.s _ iso]
    exact MMP.Mori.ProperCurve.degree_pullback_eq_zero_of_isContractedBy f rfl _ cntr _
  have ee : B.divisorPair E E = -1 := surfacePair_prime_self_eq_neg_one B.s smB B.surface.2.2 F hminus cE
  let π : Divisor B.X →+ Divisor A.X := MMP.Mori.RationalMap.transformDivisor (R := ℤ) f.toRationalMap
  have ht : π T = K := MMP.Positivity.transformDivisor_of_isPullback_divisor (f := f) hA hB bir cK rel
  have he : π E = 0 := transformDivisor_exceptional_pointBlowup A.s A.surface.1.toIsVariety A.surface.2.2 hp F hF
  let W := -T - (2 : ℤ) • E
  have hw : π W = -K := by
    change π (-T - (2 : ℤ) • E) = -K
    rw [map_sub π, map_neg π, map_zsmul π, ht, he, smul_zero, sub_zero]
  have hcomp : Subsingleton (B.divisorSections (T + E - W)) := by
    apply divisorialSections_subsingleton_of_birational_pushforward A.s f hA hB bir (T + E - W)
    change Subsingleton (Divisor.divisorialSubmodule (π (T + E - W)) ⊤)
    rw [map_sub π, map_add π, ht, he, hw, add_zero, sub_neg_eq_add]
    exact A.twiceCanonicalSections_subsingleton K hK
  obtain ⟨Z, hZ, hl⟩ := B.effective_doublePoint_transform (T + E) T F _ hKB rfl hd tt et ee hcomp
  have hpZ := MMP.Mori.RationalMap.transformDivisor_nonneg f.toRationalMap hZ
  have hlZ : Divisor.LinearlyEquivalent (π Z) (π W) := transformDivisor_linearlyEquivalent A.s f hA hB bir hl
  rw [hw] at hlZ
  have prime : ∃ P : MMP.Mori.PrimeDivisor A.X, π Z = Finsupp.single P 1 := by
    by_contra h
    exact rational (A.rationalPrime_of_anticanonical_member_not_prime hm K hK (by omega) _ hpZ hlZ
      (fun P heq => h ⟨P, heq⟩))
  obtain ⟨P, hP⟩ := prime
  obtain ⟨Q, _, hQ⟩ := eq_single_add_exceptional_of_prime_pushforward A.s A.surface.1.toIsVariety
    A.surface.2.2 hp F hF Z P hP
  let Q' : MMP.Mori.PrimeDivisor B.X := Q
  let DQ : Divisor B.X := Finsupp.single Q' 1
  have heq : Z = DQ + Z F • E := hQ
  have zeq : Divisor.LinearlyEquivalent (DQ + Z F • E) W := by
    rw [← heq]
    exact hl
  obtain ⟨_, neg, sq, rat⟩ := B.rationalPrime_of_doublePoint_transform (T + E) T F Q' _ (Z F)
    hKB rfl (hZ F) hd tt et ee zeq
  exact ⟨B, hbirOver.symm, T + E, hKB, Q', neg, sq, rat⟩

end CastelnuovoSurface

end DelPezzo
