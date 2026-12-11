import DelPezzo.Definitions
import DelPezzo.SupportingResults
import MMP.AlgebraicGeometry.Intersection.CurveDegreeAdditive
import StacksFrontier.AlgebraicGeometry.PowerFamilyBridge.Ample
import StacksFrontier.AlgebraicGeometry.AmpleTransport.Basic

/-!
Representation comparisons for semantic review. No proof of
`NegativeCurveStatement` is supplied here.
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace
open MMP.Mori

universe u

namespace DelPezzo

/-- The intrinsic canonical bundle is the second exterior power of relative
differentials, on X itself. -/
noncomputable def canonicalBundle {k : Type u} [Field k] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) : X.Modules :=
  Scheme.Hom.relativeDifferentialForms sX 2

/-- The intrinsic anticanonical bundle is the sheaf dual of Ω². -/
noncomputable def anticanonicalBundle {k : Type u} [Field k] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) : X.Modules :=
  Stacks.SheafOfModules.dualSheaf X.presheaf X.ringCatSheaf.2 (canonicalBundle sX)

/-- Intrinsic ampleness of the dual canonical bundle. The explicit
invertibility witnesses supply the ambient instances required by the ample
predicate; both will follow from the smooth-surface hypotheses. -/
def IntrinsicAnticanonicalAmple {k : Type u} [Field k] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) : Prop :=
  ∃ _hω : Stacks.Ample.IsInvertibleModule X (canonicalBundle sX),
    ∃ hωdual : Stacks.Ample.IsInvertibleModule X (anticanonicalBundle sX),
      letI := hωdual
      Stacks.Ample.IsAmple X (anticanonicalBundle sX)

section Canonical

variable {k : Type u} [Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k))
variable [QuasiCompact sX] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]

/-- Restriction to the full open subscheme reflects isomorphisms. -/
theorem nonempty_iso_of_restrict_top {F G : X.Modules}
    (h : Nonempty (F.restrict (⊤ : X.Opens).ι ≅ G.restrict (⊤ : X.Opens).ι)) :
    Nonempty (F ≅ G) := by
  obtain ⟨e⟩ := h
  let j := X.topIso.inv
  let unit (M : X.Modules) : (M.restrict (⊤ : X.Opens).ι).restrict j ≅ M :=
    ((Scheme.Modules.restrictFunctorComp j (⊤ : X.Opens).ι).app M).symm ≪≫
      (Scheme.Modules.restrictFunctorCongr X.topIso.inv_hom_id).app M ≪≫
      Scheme.Modules.restrictFunctorId.app M
  exact ⟨(unit F).symm ≪≫ (Scheme.Modules.restrictFunctor j).mapIso e ≪≫ unit G⟩

/-- A canonical divisor on a smooth surface represents the actual global
canonical bundle, rather than merely its restriction to the smooth locus. -/
theorem canonicalDivisor_global_iso (hsm : MMP.Mori.IsSmoothScheme sX)
    {K : MMP.Mori.Divisor X} (hK : K.IsCanonicalDivisor sX 2) :
    Nonempty (K.divisorialSheaf ≅ canonicalBundle sX) := by
  -- The underlying public Stacks API is enough; the MMP wrapper would import
  -- the rest of SmoothAdjunction. This is the same restriction/pullback argument.
  have hc : (smoothLocus sX).ι ≫ sX =
      ((smoothLocus sX).ι ≫ sX) ≫ 𝟙 (Spec (.of k)) := by simp
  haveI := Scheme.Hom.isIso_relativeDifferentialFormsMap_of_etale
    (smoothLocus sX).ι sX ((smoothLocus sX).ι ≫ sX) (𝟙 _) hc 2
  let eω := (Scheme.Modules.restrictFunctorIsoPullback (smoothLocus sX).ι).app
      (Scheme.Hom.relativeDifferentialForms sX 2) ≪≫
    asIso (Scheme.Hom.relativeDifferentialFormsMap (smoothLocus sX).ι sX
      ((smoothLocus sX).ι ≫ sX) (𝟙 _) hc 2)
  have e : K.divisorialSheaf.restrict (smoothLocus sX).ι ≅
      (canonicalBundle sX).restrict (smoothLocus sX).ι := hK.iso ≪≫ eω.symm
  have hrestrict : Nonempty (K.divisorialSheaf.restrict (smoothLocus sX).ι ≅
      (canonicalBundle sX).restrict (smoothLocus sX).ι) := ⟨e⟩
  have htop : smoothLocus sX = ⊤ := hsm
  rw [htop] at hrestrict
  exact nonempty_iso_of_restrict_top hrestrict

/-- Ampleness is preserved by a genuine isomorphism of invertible sheaves. -/
theorem stacks_isAmple_iff_of_iso {L M : X.Modules}
    [Stacks.Ample.IsInvertibleModule X L] [Stacks.Ample.IsInvertibleModule X M]
    (e : L ≅ M) : Stacks.Ample.IsAmple X L ↔ Stacks.Ample.IsAmple X M := by
  rw [← Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X L,
    ← Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X M]
  exact ⟨Scheme.Modules.isAmple_of_iso e, Scheme.Modules.isAmple_of_iso e.symm⟩

/-- O(-K) is the sheaf dual of the actual canonical bundle. -/
theorem anticanonicalDivisor_global_iso (hsm : MMP.Mori.IsSmoothScheme sX)
    {K : MMP.Mori.Divisor X} (hK : K.IsCanonicalDivisor sX 2)
    (hcart : K.IsCartier) :
    Nonempty ((-K).divisorialSheaf ≅ anticanonicalBundle sX) := by
  obtain ⟨eK⟩ := canonicalDivisor_global_iso sX hsm hK
  let T := Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf
  let pair : (T.obj (canonicalBundle sX)).obj (-K).divisorialSheaf ≅
      SheafOfModules.unit X.ringCatSheaf :=
    (T.mapIso eK.symm).app _ ≪≫ hcart.divisorialSheafTensorIso hcart.neg ≪≫
      eqToIso (congrArg MMP.Mori.Divisor.divisorialSheaf (add_neg_cancel K)) ≪≫
      MMP.Mori.Divisor.divisorialSheafZeroIso
  exact ⟨Stacks.SheafOfModules.Invertible.tensorInverseIsoDualSheaf
    X.presheaf X.ringCatSheaf.2 (canonicalBundle sX) (-K).divisorialSheaf pair⟩

/-- A canonical representative's ample negative is equivalent to intrinsic
anticanonical ampleness. There is no additional representability assumption. -/
theorem hasAmpleAnticanonicalDivisor_iff_intrinsic
    [IsIntegral X] [MMP.Mori.IsVariety k sX]
    (hsm : MMP.Mori.IsSmoothScheme sX) (hdim : topologicalKrullDim X = 2) :
    HasAmpleAnticanonicalDivisor sX ↔ IntrinsicAnticanonicalAmple sX := by
  have hc := MMP.Threefold.Resolution.isCartier_of_isSmoothScheme hsm
  have isoInv {L M : X.Modules} [Stacks.Ample.IsInvertibleModule X L]
      (e : L ≅ M) : Stacks.Ample.IsInvertibleModule X M := by
    haveI : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L :=
      (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry
        X.presheaf X.ringCatSheaf.2 L).2 inferInstance
    exact (Stacks.SheafOfModules.isInvertible_of_iso
      X.presheaf X.ringCatSheaf.2 e).toAlgebraicGeometry
  constructor
  · rintro ⟨K, hK, hneg, hamp⟩
    haveI := (hc K).isInvertibleModule_divisorialSheaf
    haveI := hneg.isInvertibleModule_divisorialSheaf
    obtain ⟨eK⟩ := canonicalDivisor_global_iso sX hsm hK
    obtain ⟨eA⟩ := anticanonicalDivisor_global_iso sX hsm hK (hc K)
    haveI hω := isoInv eK
    haveI hA := isoInv eA
    exact ⟨hω, hA, (stacks_isAmple_iff_of_iso eA).1 hamp⟩
  · rintro ⟨hω, hA, hamp⟩
    letI := hω
    letI := hA
    obtain ⟨K, hK⟩ := MMP.Mori.exists_isCanonicalDivisor_of_isSmoothScheme sX hsm hdim
    obtain ⟨eA⟩ := anticanonicalDivisor_global_iso sX hsm hK (hc K)
    haveI := (hc (-K)).isInvertibleModule_divisorialSheaf
    exact ⟨K, hK, hc (-K), (stacks_isAmple_iff_of_iso eA).2 hamp⟩

/-- Anticanonical ampleness does not depend on which canonical divisor
represents Ω². -/
theorem canonical_representative_ample_iff (hsm : MMP.Mori.IsSmoothScheme sX)
    {K K' : MMP.Mori.Divisor X} (hK : K.IsCanonicalDivisor sX 2)
    (hK' : K'.IsCanonicalDivisor sX 2) (hneg : (-K).IsCartier)
    (hneg' : (-K').IsCartier) : (-K).IsAmple hneg ↔ (-K').IsAmple hneg' := by
  obtain ⟨e⟩ := anticanonicalDivisor_global_iso sX hsm hK (by simpa using hneg.neg)
  obtain ⟨e'⟩ := anticanonicalDivisor_global_iso sX hsm hK' (by simpa using hneg'.neg)
  haveI := hneg.isInvertibleModule_divisorialSheaf
  haveI := hneg'.isInvertibleModule_divisorialSheaf
  exact stacks_isAmple_iff_of_iso (e ≪≫ e'.symm)

end Canonical

section Curves

variable {k : Type u} [Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k))
variable [IsIntegral X] [LocallyOfFiniteType sX] [IsLocallyNoetherian X] [IsNormal X]

include sX in
/-- Every integral curve, including a singular one, on a dimension-two
variety is represented by a coefficient-one prime divisor. This short adapter
follows the private source argument in MinimalResolutionCanonicalNef. -/
theorem exists_primeDivisor_of_integralCurve (hdim : topologicalKrullDim X = 2)
    {C : X.IdealSheafData} (hC : MMP.Mori.IsCurveIn C) :
    ∃ P : MMP.Mori.PrimeDivisor X, P.idealSheaf = C := by
  haveI : IsIntegral C.subscheme := hC.1
  obtain ⟨c, hcC, _⟩ := hC.exists_isGenericPoint
  have hcoh : Order.coheight c = 1 := by
    have h := MMP.Flips.topologicalKrullDim_closure_singleton_add_coheight sX c
    rw [hcC, ← topologicalKrullDim_subscheme_eq, hC.2, hdim] at h
    generalize Order.coheight c = d at h ⊢
    induction d using ENat.recTopCoe with
    | top => exact absurd h (by decide)
    | coe d =>
      have : 1 + d = 2 := Nat.cast_injective (R := WithBot ℕ∞) (by push_cast; exact h)
      obtain rfl : d = 1 := by omega
      rfl
  let P : MMP.Mori.PrimeDivisor X := AlgebraicGeometry.PrimeDivisor.ofCoheightOne c hcoh
  have hP : P.genericPoint = c := AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne _ _
  refine ⟨P, ?_⟩
  rw [← vanishingIdeal_closure_genericPoint_eq_idealSheaf, hP,
    ← vanishingIdeal_support_eq_self C]
  exact congrArg _ (TopologicalSpace.Closeds.ext hcC)

/-- Prime divisors quantify over exactly all integral curves on the surface. -/
theorem isCurveIn_iff_exists_primeDivisor (hX : MMP.Mori.IsVariety k sX)
    (hdim : topologicalKrullDim X = 2) (C : X.IdealSheafData) :
    MMP.Mori.IsCurveIn C ↔ ∃ P : MMP.Mori.PrimeDivisor X, P.idealSheaf = C := by
  constructor
  · exact exists_primeDivisor_of_integralCurve sX hdim
  · rintro ⟨P, rfl⟩
    exact MMP.Flips.isCurveIn_idealSheaf_of_topologicalKrullDim_eq_two hX hdim P

end Curves

section Intersection

variable {k : Type u} [Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k))
variable [QuasiCompact sX] [IsLocallyNoetherian X] [IsNormal X]
variable (C : X.IdealSheafData) [IsProper (C.subschemeι ≫ sX)]
variable (hdim : topologicalKrullDim C.subscheme ≤ 1)

/-- MMP's intersection predicate for an actual Cartier divisor is precisely
the rational cast of the integer degree of its restricted invertible sheaf. -/
theorem isIntersectionNumber_iff_integerDegree (D : MMP.Mori.Divisor X)
    (hD : D.IsCartier) (n : ℚ) :
    MMP.Mori.IsIntersectionNumber sX (MMP.Mori.Divisor.toQDivisor D) C n ↔
      n = (MMP.Mori.Divisor.degreeOn k sX C.subschemeι hdim D hD : ℚ) := by
  constructor
  · rintro ⟨_, hdim', hQ, hn⟩
    rw [MMP.Mori.QDivisor.intersectionNumber_toQDivisor k sX C.subschemeι hdim' D hD hQ]
      at hn
    exact hn.symm
  · intro hn
    refine ⟨inferInstance, hdim, MMP.Mori.QDivisor.isQCartier_toQDivisor hD, ?_⟩
    rw [MMP.Mori.QDivisor.intersectionNumber_toQDivisor k sX C.subschemeι hdim D hD]
    exact hn.symm

end Intersection

section SelfIntersection

variable {k : Type u} [Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k))
variable [QuasiCompact sX] [IsLocallyNoetherian X] [IsNormal X] [IsProper sX]

/-- On the smooth surface, the negative-intersection predicate is exactly
negativity of the conventional integer degree of O_X(C) restricted to C.
The proof does not assume C smooth. -/
theorem hasNegativeSelfIntersection_iff_integerSelfDegree
    (hX : MMP.Mori.IsVariety k sX) (hsm : MMP.Mori.IsSmoothScheme sX)
    (hdim : topologicalKrullDim X = 2) (P : MMP.Mori.PrimeDivisor X) :
    HasNegativeSelfIntersection sX P ↔
      MMP.Mori.Divisor.degreeOn k sX P.idealSheaf.subschemeι
        (MMP.Flips.isCurveIn_idealSheaf_of_topologicalKrullDim_eq_two hX hdim P).2.le
        (Finsupp.single P (1 : ℤ) : MMP.Mori.Divisor X)
        (MMP.Threefold.Resolution.isCartier_of_isSmoothScheme hsm _) < 0 := by
  let D : MMP.Mori.Divisor X := Finsupp.single P 1
  let hC := MMP.Flips.isCurveIn_idealSheaf_of_topologicalKrullDim_eq_two hX hdim P
  let hD := MMP.Threefold.Resolution.isCartier_of_isSmoothScheme hsm D
  have hn (n : ℚ) : MMP.Mori.IsIntersectionNumber sX (Finsupp.single P 1) P.idealSheaf n ↔
      n = (D.degreeOn k sX P.idealSheaf.subschemeι hC.2.le hD : ℚ) := by
    simpa only [D, MMP.Threefold.Resolution.toQDivisor_single, Int.cast_one] using
      isIntersectionNumber_iff_integerDegree sX P.idealSheaf hC.2.le D hD n
  change (∃ n : ℚ, MMP.Mori.IsIntersectionNumber sX
    (Finsupp.single P 1) P.idealSheaf n ∧ n < 0) ↔ _
  simp_rw [hn]
  constructor
  · rintro ⟨_, rfl, h⟩
    exact_mod_cast h
  · intro h
    exact ⟨_, rfl, by exact_mod_cast h⟩

end SelfIntersection

section SurfaceInterfaces

variable {k : Type u} [Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k))

/-- Every ambient interface in the canonical comparison is derived from the
exact original surface predicate. -/
theorem surface_anticanonical_iff_intrinsic
    (hX : IsSmoothProjectiveIntegralSurface sX) :
    letI : AlgebraicGeometry.IsProjectiveVariety k sX := hX.1
    letI : MMP.Mori.IsVariety k sX :=
      ((MMP.Mori.isProjectiveVariety_iff k sX).1 hX.1).1
    letI : Smooth sX := hX.2.1
    letI : IsIntegral X := (inferInstance : MMP.Mori.IsVariety k sX).toIsIntegral
    letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
    letI : IsNormal X := isNormal_of_isRegular X (isRegular_of_smooth_over_field sX)
    letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
    HasAmpleAnticanonicalDivisor sX ↔ IntrinsicAnticanonicalAmple sX := by
  letI : AlgebraicGeometry.IsProjectiveVariety k sX := hX.1
  letI : MMP.Mori.IsVariety k sX :=
    ((MMP.Mori.isProjectiveVariety_iff k sX).1 hX.1).1
  letI : Smooth sX := hX.2.1
  letI : IsIntegral X := (inferInstance : MMP.Mori.IsVariety k sX).toIsIntegral
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  letI : IsNormal X := isNormal_of_isRegular X (isRegular_of_smooth_over_field sX)
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  exact hasAmpleAnticanonicalDivisor_iff_intrinsic sX
    ((MMP.Mori.isSmoothScheme_iff sX).2 hX.2.1) hX.2.2

/-- The original surface predicate suffices for coverage of all integral
closed curves, including singular curves. -/
theorem surface_integralCurves_iff_primeDivisors
    (hX : IsSmoothProjectiveIntegralSurface sX) :
    letI : AlgebraicGeometry.IsProjectiveVariety k sX := hX.1
    letI : MMP.Mori.IsVariety k sX :=
      ((MMP.Mori.isProjectiveVariety_iff k sX).1 hX.1).1
    letI : Smooth sX := hX.2.1
    letI : IsIntegral X := (inferInstance : MMP.Mori.IsVariety k sX).toIsIntegral
    letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
    letI : IsNormal X := isNormal_of_isRegular X (isRegular_of_smooth_over_field sX)
    letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
    ∀ C : X.IdealSheafData,
      MMP.Mori.IsCurveIn C ↔ ∃ P : MMP.Mori.PrimeDivisor X, P.idealSheaf = C := by
  letI : AlgebraicGeometry.IsProjectiveVariety k sX := hX.1
  letI : MMP.Mori.IsVariety k sX :=
    ((MMP.Mori.isProjectiveVariety_iff k sX).1 hX.1).1
  letI : Smooth sX := hX.2.1
  letI : IsIntegral X := (inferInstance : MMP.Mori.IsVariety k sX).toIsIntegral
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  letI : IsNormal X := isNormal_of_isRegular X (isRegular_of_smooth_over_field sX)
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  intro C
  exact isCurveIn_iff_exists_primeDivisor sX inferInstance hX.2.2 C

/-- The integer self-degree comparison applies to the exact original surface
predicate. Every ambient instance is derived, and the curve need not be smooth. -/
theorem surface_negativeSelfIntersection_iff_integerDegree
    (hX : IsSmoothProjectiveIntegralSurface sX) :
    letI : AlgebraicGeometry.IsProjectiveVariety k sX := hX.1
    letI : MMP.Mori.IsVariety k sX :=
      ((MMP.Mori.isProjectiveVariety_iff k sX).1 hX.1).1
    letI : Smooth sX := hX.2.1
    letI : IsIntegral X := (inferInstance : MMP.Mori.IsVariety k sX).toIsIntegral
    letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
    letI : IsNormal X := isNormal_of_isRegular X (isRegular_of_smooth_over_field sX)
    letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
    ∀ P : MMP.Mori.PrimeDivisor X,
      HasNegativeSelfIntersection sX P ↔
        MMP.Mori.Divisor.degreeOn k sX P.idealSheaf.subschemeι
          (MMP.Flips.isCurveIn_idealSheaf_of_topologicalKrullDim_eq_two
            (inferInstance : MMP.Mori.IsVariety k sX) hX.2.2 P).2.le
          (Finsupp.single P (1 : ℤ) : MMP.Mori.Divisor X)
          (MMP.Threefold.Resolution.isCartier_of_isSmoothScheme
            ((MMP.Mori.isSmoothScheme_iff sX).2 hX.2.1) _) < 0 := by
  letI : AlgebraicGeometry.IsProjectiveVariety k sX := hX.1
  letI : MMP.Mori.IsVariety k sX :=
    ((MMP.Mori.isProjectiveVariety_iff k sX).1 hX.1).1
  letI : Smooth sX := hX.2.1
  letI : IsIntegral X := (inferInstance : MMP.Mori.IsVariety k sX).toIsIntegral
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  letI : IsNormal X := isNormal_of_isRegular X (isRegular_of_smooth_over_field sX)
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  intro P
  exact hasNegativeSelfIntersection_iff_integerSelfDegree sX inferInstance
    ((MMP.Mori.isSmoothScheme_iff sX).2 hX.2.1) hX.2.2 P

end SurfaceInterfaces

end DelPezzo
