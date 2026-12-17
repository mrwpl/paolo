import FanoThreefolds.NativeGenusBoundImageRoots
import FanoThreefolds.PanelBPointedSurfaceModels
import FanoThreefolds.PanelEPrimitiveSectionTests
import DelPezzo.BlowupCriterionPlane
import DelPezzo.MinimalDelPezzo
import DelPezzo.ExceptionalClassPrimes

/-! Existence of a line on a smooth del Pezzo surface with indivisible
canonical class. The curve carries the degree of the actual restricted
ambient polarization. -/

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.Picard (ofScheme schemePullbackClassHom)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open MMP.Mori (degreeOn Divisor)
open DelPezzo

universe u
namespace FanoThreefolds.PanelE.GenusBound.Ratio
attribute [local instance] recognitionDivisorInvertible MvPolynomial.gradedAlgebra
  FanoThreefolds.PanelB.recognitionFixedMonoidal

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {S X : Scheme.{u}}

private theorem plane_third (r : S ⟶ Spec (.of k)) (hs : IsSmoothProjectiveIntegralSurface r)
    (wi : Stacks.SheafOfModules.IsInvertible S.presheaf S.ringCatIsSheaf (DelPezzo.canonicalBundle r))
    (e : S ≅ AlgebraicGeometry.Proj (polyGrading k 2)) (face : e.hom ≫ projToSpecCoeff k 2 = r) :
    ∃ b : ofScheme S, (3 : ℤ) • b = CubicPicard.canonical r hs := by
  let T := twistingSheaf (polyGrading k 2) (-3)
  let ti := Stacks.PicardUFD.isInvertible_twistingSheaf k 2 (-3)
  let γ := Stacks.PicardUFD.twistPicardHom k 2
  let f := schemePullbackClassHom e.hom
  let W := DelPezzo.canonicalBundle r
  let iso : (Scheme.Modules.pullback e.hom).obj T ≅ W :=
    (Scheme.Modules.pullback e.hom).mapIso (BlowupCriterion.planeCanonicalIsoTwist k).symm ≪≫
      DelPezzo.canonicalBundle_isoPullback r (projToSpecCoeff k 2) e face
  have cmp : f (γ (-3)) = CubicPicard.canonical r hs :=
    CubicPicard.pullbackClass_of_iso e.hom T W ti wi iso
  refine ⟨f (γ (-1)),?_⟩
  have h : γ (-3) = (3 : ℤ) • γ (-1) := by
    calc
      _ = γ ((3 : ℤ) • (-1 : ℤ)) := congrArg γ (by decide)
      _ = _ := map_zsmul γ 3 (-1)
  rw [← map_zsmul,← h]
  exact cmp

private theorem minus_one_degree (A : CastelnuovoSurface k)
    [AlgebraicGeometry.IsProjectiveVariety k A.s] [Smooth A.s]
    [IsLocallyNoetherian A.X] [IsNormal A.X] [CompactSpace A.X]
    (G : A.X.Modules) [Stacks.Ample.IsInvertibleModule A.X G]
    (pol : G ≅ DelPezzo.anticanonicalBundle A.s)
    (P : MMP.Mori.PrimeDivisor A.X) (minus : MMP.Mori.IsMinusOneCurve A.s P) :
    ∃ (B : A.X.IdealSheafData) (_ : IsIntegral B.subscheme)
      (d : topologicalKrullDim B.subscheme = 1) (p : IsProper (B.subschemeι ≫ A.s)),
      letI := p
      degreeOn k A.s B.subschemeι d.le G = 1 := by
  letI : MMP.Mori.IsVariety k A.s := A.surface.1.toIsVariety
  letI : IsProper A.s := isProper_of_isProjectiveMorphism _ A.surface.1.isProjective
  obtain ⟨K,hK⟩ := A.exists_canonicalRepresentative
  let E : Divisor A.X := Finsupp.single P 1
  have neg : A.primeDegree (-K) P = -A.divisorPair E K :=
    (A.divisorPair_single_eq_primeDegree P (-K)).symm.trans (A.divisorPair_neg_right E K)
  have one : A.primeDegree (-K) P = 1 := neg.trans
    ((congrArg Neg.neg ((A.isMinusOneCurve_iff_divisorPairs K hK P).1 minus).2).trans (by decide))
  have curve := MMP.Flips.isCurveIn_idealSheaf_of_topologicalKrullDim_eq_two
    A.surface.1.toIsVariety A.surface.2.2 P
  let sm := (MMP.Mori.isSmoothScheme_iff A.s).2 A.surface.2.1
  let cart := MMP.Threefold.Resolution.isCartier_of_isSmoothScheme sm
  letI := (cart (-K)).isInvertibleModule_divisorialSheaf
  obtain ⟨ek⟩ := anticanonicalDivisor_global_iso A.s sm hK (cart K)
  letI proper : IsProper (P.idealSheaf.subschemeι ≫ A.s) := properCutProjection A.s P.idealSheaf
  refine ⟨P.idealSheaf,curve.1,curve.2,proper,?_⟩
  exact (MMP.Mori.degreeOn_eq_of_iso k A.s P.idealSheaf.subschemeι curve.2.le
    (pol ≪≫ ek.symm)).trans one

set_option maxHeartbeats 600000 in
private theorem surface_line (r : S ⟶ Spec (.of k)) (hs : IsSmoothProjectiveIntegralSurface r)
    (ample : IntrinsicAnticanonicalAmple r)
    (G : S.Modules) [Stacks.Ample.IsInvertibleModule S G]
    (pol : G ≅ DelPezzo.anticanonicalBundle r)
    (primitive : ∀ m : ℤ, 1 < m → ∀ b : ofScheme S, m • b ≠ CubicPicard.canonical r hs) :
    ∃ (B : S.IdealSheafData) (_ : IsIntegral B.subscheme)
      (d : topologicalKrullDim B.subscheme = 1) (p : IsProper (B.subschemeι ≫ r)),
      letI := p
      degreeOn k r B.subschemeι d.le G = 1 := by
  letI : AlgebraicGeometry.IsProjectiveVariety k r := hs.1
  letI : MMP.Mori.IsVariety k r := hs.1.toIsVariety
  letI : Smooth r := hs.2.1
  letI : IsIntegral S := hs.1.toIsVariety.toIsIntegral
  letI : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian r
  letI : IsNormal S := isNormal_of_isRegular S (isRegular_of_smooth_over_field r)
  letI : CompactSpace S := QuasiCompact.compactSpace_of_compactSpace r
  let sm := (MMP.Mori.isSmoothScheme_iff r).2 hs.2.1
  have pos : HasAmpleAnticanonicalDivisor r :=
    (hasAmpleAnticanonicalDivisor_iff_intrinsic r sm hs.2.2).mpr ample
  by_cases h : ∃ P : MMP.Mori.PrimeDivisor S, MMP.Mori.IsMinusOneCurve r P
  · obtain ⟨P,minus⟩ := h
    let A : CastelnuovoSurface k := ⟨S,r,hs,
      (cohomologyStatement_proved k S r hs pos).1 1 (by decide),
      bicanonicalVanishingStatement_proved k S r hs pos⟩
    exact minus_one_degree A G pol P minus
  have minimal : ∀ P : MMP.Mori.PrimeDivisor S, ¬ MMP.Mori.IsMinusOneCurve r P :=
    fun P hm => h ⟨P,hm⟩
  rcases minimalDelPezzoStatement_proved k S r hs pos minimal with ⟨e,face⟩ | split
  · obtain ⟨b,eq⟩ := plane_third r hs (canonicalBundle_invertible r sm hs.2.2) e face
    exact (primitive 3 (by decide) b eq).elim
  · obtain ⟨b,eq⟩ := PanelB.DegreeBound.has_half_canonical_of_split r hs split
    exact (primitive 2 (by decide) b eq).elim

set_option maxHeartbeats 600000 in
/-- The resulting curve is inside the supplied hyperplane.
Its degree is taken against the restriction of L. -/
theorem image_surface_line (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dx : topologicalKrullDim X = 3)
    (L : X.Modules) [iL : Stacks.Ample.IsInvertibleModule X L]
    (ample : Scheme.Modules.IsAmple X L)
    (square : Nonempty (sheafDual (FanoThreefolds.canonicalBundle s) ≅ L ⊗ L))
    (l : X.picardGroup →+ ℤ) (one : l (X.picardClass L iL) = 1)
    (t : L.sections) (reg : IsRegularSection _ _ t)
    (surf : IsSmoothProjectiveIntegralSurface ((zeroScheme X L (t.eval (op ⊤))).subschemeι ≫ s)) :
    let D := zeroScheme X L (t.eval (op ⊤))
    let r := D.subschemeι ≫ s
    let G := (Scheme.Modules.pullback D.subschemeι).obj L
    letI := isInvertible_pullbackObj D.subschemeι L
    ∃ (B : D.subscheme.IdealSheafData) (_ : IsIntegral B.subscheme)
      (d : topologicalKrullDim B.subscheme = 1) (p : IsProper (B.subschemeι ≫ r)),
      letI := p
      degreeOn k r B.subschemeι d.le G = 1 := by
  intro D r G
  letI : IsProjectiveVariety k r := surf.1
  letI : MMP.Mori.IsVariety k r := surf.1.toIsVariety
  letI : Smooth r := surf.2.1
  letI : LocallyOfFinitePresentation r :=
    AlgebraicGeometry.instLocallyOfFinitePresentationOfSmooth r (hf := surf.2.1)
  letI : IsIntegral D.subscheme := surf.1.toIsVariety.toIsIntegral
  letI : IsLocallyNoetherian D.subscheme := LocallyOfFiniteType.isLocallyNoetherian r
  letI : IsNormal D.subscheme := isNormal_of_isRegular _ (isRegular_of_smooth_over_field r)
  letI : CompactSpace D.subscheme := QuasiCompact.compactSpace_of_compactSpace r
  letI : Stacks.Divisors.IsEffectiveCartierDivisor D :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X L t).2 reg
  letI : Stacks.Ample.IsInvertibleModule X (Stacks.Divisors.divisorSheaf D) :=
    Stacks.Divisors.isInvertible_divisorSheaf D
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj D.subschemeι L
  obtain ⟨_,⟨pol⟩,ha,_⟩ := PanelB.DegreeBound.adjointSurface_of_regular_member
    s dx L ample square t reg surf.2.1 inferInstance surf.2.2
  let W := DelPezzo.canonicalBundle r
  letI wi : Stacks.SheafOfModules.IsInvertible D.subscheme.presheaf D.subscheme.ringCatSheaf.2 W :=
    canonicalBundle_invertible r ((MMP.Mori.isSmoothScheme_iff r).2 surf.2.1) surf.2.2
  letI gi : Stacks.SheafOfModules.IsInvertible D.subscheme.presheaf D.subscheme.ringCatSheaf.2 G :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 (isInvertible_pullbackObj D.subschemeι L)
  let ev : sheafDual W ⊗ W ≅ 𝟙_ D.subscheme.Modules :=
    @asIso _ _ _ _ (Stacks.SheafOfModules.evaluation D.subscheme.presheaf D.subscheme.ringCatSheaf.2 W)
      (Stacks.SheafOfModules.Invertible.isIso_evaluation D.subscheme.presheaf D.subscheme.ringCatSheaf.2 W)
  let h := X.picardClass L iL
  let R := schemePullbackClassHom D.subschemeι
  let K := CubicPicard.canonical r surf
  letI : SymmetricCategory D.subscheme.Modules :=
    Stacks.SheafOfModules.sheafTensorSymmetric D.subscheme.sheaf.obj D.subscheme.ringCatSheaf.property
  have anti : R h = -K :=
    (CubicPicard.pullbackClass_of_iso D.subschemeι L G _ gi (Iso.refl _)).trans
      (Stacks.SheafOfModules.picardClass_eq_neg_of_isTrivial_tensorSheaf D.subscheme W G wi gi
        (Stacks.SheafOfModules.isInvertible_schemeTensor _ W G wi gi) ⟨β_ W G ≪≫ whiskerRightIso pol W ≪≫ ev⟩)
  have ampD := Scheme.Modules.isAmple_of_iso (invertibleSheafIsoZeroSchemeOfIsRegularSection L t reg) ample
  apply surface_line r surf ha G pol
  intro m large b eq
  apply ImageRoots.no_root s dx D ampD h l one m large (-b)
  exact (smul_neg m b).trans ((congrArg Neg.neg eq).trans anti.symm)

end FanoThreefolds.PanelE.GenusBound.Ratio
