import FanoThreefolds.PanelEPointResiduals
import StacksFrontier.AlgebraicGeometry.AmplePullbackDatum.Composition
import StacksFrontier.AlgebraicGeometry.RelativelyAmple.AffineBase
import StacksFrontier.AlgebraicGeometry.PicardGroup.PullbackHom
import FanoThreefolds.DegreeOneSectionRingCohomology
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeExactSequenceTwistDivisor
import FanoThreefolds.PanelEPointCanonical
import FanoThreefolds.PanelEGenus

section

open AlgebraicGeometry CategoryTheory
open Stacks.Ample (tensorPowModule)
open Stacks.SheafOfModules (schemeTensor pullbackPicardHom)
universe u
namespace FanoThreefolds.PanelE

noncomputable abbrev pointLineClass {X : Scheme.{u}} (L : X.Modules) [i : Stacks.Ample.IsInvertibleModule X L] :=
  X.picardClass L ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 i)

private theorem plusNefMultiple {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
    [IsProjectiveVariety k s] (P N : X.Modules) [Stacks.Ample.IsInvertibleModule X P]
    [Stacks.Ample.IsInvertibleModule X N] (amp : Scheme.Modules.IsAmple X P) (nef : MMP.Mori.IsNef k s N)
    (m : ℕ) (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L] (eqn : pointLineClass L = pointLineClass P + m • pointLineClass N) :
    Scheme.Modules.IsAmple X L := by
  induction m generalizing L with
  | zero =>
    obtain ⟨e⟩ := (X.picardClass_eq_iff P L _ _).mp (by simpa only [zero_smul,add_zero] using eqn.symm)
    exact Scheme.Modules.isAmple_of_iso e amp
  | succ m ih =>
    let c := pointLineClass P + m • pointLineClass N
    let M := picardRep c
    letI : Stacks.Ample.IsInvertibleModule X M := isInvertible_picardRep c
    have hM : pointLineClass M = c := picardClass_picardRep c
    refine pointAmpleNef s M N L (ih M hM) nef ?_
    change pointLineClass L = pointLineClass M + pointLineClass N
    rw [hM,eqn,succ_nsmul]
    exact (add_assoc _ _ _).symm

private theorem pullbackClassOfLine {V X : Scheme.{u}} (f : V ⟶ X) (H : X.Modules)
    [Stacks.Ample.IsInvertibleModule X H] :
    letI := isInvertible_pullbackObj f H
    pointLineClass ((Scheme.Modules.pullback f).obj H) = pullbackPicardHom f (pointLineClass H) :=
  (Stacks.SheafOfModules.pullbackPicardHom_picardClass f H _).symm

/-- A relative ample line can be made absolutely ample by a large actual
integral power of the pullback of an ample line from the base. -/
theorem pointAmpleThreshold {k : Type u} [Field k] {X V : Scheme.{u}} (s : X ⟶ Spec (.of k))
    [IsProjectiveVariety k s] (f : V ⟶ X) (T : V.Modules) (H : X.Modules)
    [Stacks.Ample.IsInvertibleModule V T] [Stacks.Ample.IsInvertibleModule X H]
    (rel : Stacks.RelativeAmple.IsRelativelyAmple f T) (a : Scheme.Modules.IsAmple X H) :
    ∃ m : ℕ, ∃ (P : V.Modules) (inv : Stacks.Ample.IsInvertibleModule V P),
      letI := inv
      Scheme.Modules.IsAmple V P ∧ pointLineClass P = pointLineClass T + (m+1 : ℕ) • (pullbackPicardHom f (pointLineClass H)) := by
  let hrel := Scheme.Modules.isRelativelyAmple_of_isAmple s H a
  obtain ⟨m,threshold⟩ := Stacks.AmplePullbackDatum.exists_threshold_isRelativelyAmple_comp f s T H rel hrel
  let n := m+1
  let M := tensorPowModule X H (n : ℤ)
  let W := Stacks.AmpleLocallyClosed.pullbackModule f M
  letI : Stacks.Ample.IsInvertibleModule V W :=
    Stacks.RingedSpace.modulePullback_isInvertible_algebraicGeometry f.toLRSHom.toShHom M inferInstance
  let P := schemeTensor V T W
  letI : Stacks.Ample.IsInvertibleModule V P := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).1
    (Stacks.SheafOfModules.isInvertible_schemeTensor V T W
      ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 inferInstance)
      ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 inferInstance))
  have hp := Scheme.Modules.isAmple_of_isRelativelyAmple (f ≫ s) P (threshold n (Nat.le_succ m))
  refine ⟨m,P,inferInstance,hp,?_⟩
  have wc : pointLineClass W = pullbackPicardHom f (pointLineClass M) := by
    letI := isInvertible_pullbackObj f M
    exact ((V.picardClass_eq_iff W ((Scheme.Modules.pullback f).obj M) _ _).2
      ⟨(modulePullbackIsoSchemePullback f).app M⟩).trans (pullbackClassOfLine f M)
  have mc : pointLineClass M = (n : ℤ) • pointLineClass H := PanelB.DegreeBound.amplePower_picardClass H _
  calc
    pointLineClass P = pointLineClass T + pointLineClass W := Stacks.SheafOfModules.picardClass_schemeTensor V T W _ _
    _ = pointLineClass T + n • (pullbackPicardHom f (pointLineClass H)) := by rw [wc,mc,map_zsmul,natCast_zsmul]

/-- On a point blowup put b=[π*H], t=[O(−E)]. In the presence of a nef
square-divided residual with class b+2t, the class 2b+3t is ample. -/
theorem pointAdjointAmple {k : Type u} [Field k] {X V : Scheme.{u}} (s : X ⟶ Spec (.of k))
    [IsProjectiveVariety k s] (f : V ⟶ X) [IsProjectiveVariety k (f ≫ s)]
    (T : V.Modules) (H : X.Modules) (N L : V.Modules)
    [Stacks.Ample.IsInvertibleModule V T] [Stacks.Ample.IsInvertibleModule X H]
    [Stacks.Ample.IsInvertibleModule V N] [Stacks.Ample.IsInvertibleModule V L]
    (rel : Stacks.RelativeAmple.IsRelativelyAmple f T) (amp : Scheme.Modules.IsAmple X H)
    (nef : MMP.Mori.IsNef k (f ≫ s) N)
    (res : pointLineClass N = pullbackPicardHom f (pointLineClass H) + (2 : ℤ) • pointLineClass T)
    (clsL : pointLineClass L = (2 : ℤ) • pullbackPicardHom f (pointLineClass H) + (3 : ℤ) • pointLineClass T) :
    Scheme.Modules.IsAmple V L := by
  obtain ⟨m,P,p,hP,eqP⟩ := pointAmpleThreshold s f T H rel amp
  letI := p
  let power : ℤ := 2*(m:ℤ)+1
  let R := tensorPowModule V L power
  have eqR : pointLineClass R = power • pointLineClass L := PanelB.DegreeBound.amplePower_picardClass L _
  have sum : pointLineClass R = pointLineClass P + (3*m+1) • pointLineClass N := by
    rw [eqR,eqP,res,clsL]
    simp only [← natCast_zsmul, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
      Nat.cast_ofNat,power]
    module
  have rAmp := plusNefMultiple (f ≫ s) P N hP nef (3*m+1) R sum
  exact PanelB.DegreeBound.ample_of_positive_picard_root R L rAmp power (by dsimp [power]; omega) eqR

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace
open Stacks.SheafOfModules (pullbackPicardHom pullbackPicardHom_picardClass pullbackPicardHom_comp_apply)

universe u
namespace FanoThreefolds.PanelE
attribute [local instance] recognitionDivisorInvertible

@[instance_reducible] noncomputable local instance pointRestrictionTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- Vanishing of the preceding actual first cohomology makes restriction to
the effective Cartier divisor surjective on sections of the specified line. -/
theorem pointCartierRestriction_of_vanishing {k : Type u} [Field k] {W : Scheme.{u}}
    (s : W ⟶ Spec (.of k)) [IsProper s] (D : W.IdealSheafData)
    [Stacks.Divisors.IsEffectiveCartierDivisor D] (M B : W.Modules)
    [Stacks.Ample.IsInvertibleModule W M] (e : M ⊗ Stacks.Divisors.divisorSheaf D ≅ B)
    (van : Subsingleton (cohomologyOverField k s M 1)) :
    Function.Surjective (pullbackGlobalSections D.subschemeι B) := by
  let L := M ⊗ Stacks.Divisors.divisorSheaf D
  let g := (Scheme.Modules.pullbackPushforwardAdjunction D.subschemeι).unit.app L
  obtain ⟨_,seq⟩ := Stacks.Divisors.isShortExactTwistSequence_canonicalSections D M
  obtain ⟨_,_,_,exact₂,_⟩ := exists_cohomologyOverField_longExactSequence k s seq
  have onto : Function.Surjective (cohomologyOverFieldMap k s g 0).hom :=
    fun y => (exact₂ 0 y).mp (van.elim _ _)
  apply DegreeOneResume.restrictionSurjectiveOfIso D.subschemeι e
  rw [pullbackGlobalSections_eq_unit]
  exact (surjective_cohomologyOverFieldMap_zero_iff k s g).mp onto

/-- Restriction of the pullback of the original line to the exceptional divisor
of a point has a nonzero section, including when the original line had a base point. -/
theorem pointExceptionalRestriction_nontrivial {X : Scheme.{u}}
    (x : X) (hx : IsClosed ({x} : Set X)) (H : X.Modules)
    [Stacks.Ample.IsInvertibleModule X H] :
    let I := Scheme.IdealSheafData.vanishingIdeal (⟨{x},hx⟩ : Closeds X)
    let E := exceptionalIdeal I
    Nonempty E.subscheme →
    Nontrivial Γ((Scheme.Modules.pullback E.subschemeι).obj ((Scheme.Modules.pullback (blowUpToBase I)).obj H),⊤) := by
  intro I E hE
  let f := blowUpToBase I
  let j := E.subschemeι
  let v := Scheme.IdealSheafData.subschemeMap E I f (I.le_map_comap f)
  have tri : v ≫ I.subschemeι = j ≫ f := Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _
  letI : Subsingleton I.subscheme := subsingleton_subscheme_vanishingIdeal hx
  let z := Classical.choice hE
  letI := isInvertible_pullbackObj I.subschemeι H
  obtain ⟨e⟩ := MMP.Mori.nonempty_iso_unit_of_subsingleton ((Scheme.Modules.pullback I.subschemeι).obj H) (v z)
  let e' := (Scheme.Modules.pullbackComp j f).app H ≪≫
    (Scheme.Modules.pullbackCongr tri.symm).app H ≪≫ ((Scheme.Modules.pullbackComp v I.subschemeι).app H).symm ≪≫
    (Scheme.Modules.pullback v).mapIso e ≪≫ Scheme.Modules.pullbackUnitIso v
  letI : Nonempty (⊤ : E.subscheme.Opens) := ⟨⟨z, trivial⟩⟩
  letI : Nontrivial Γ(E.subscheme, ⊤) := Scheme.component_nontrivial E.subscheme ⊤
  let EΓ : Γ((Scheme.Modules.pullback j).obj ((Scheme.Modules.pullback f).obj H),⊤) ≃
      Γ(E.subscheme,⊤) := (sectionsLinearEquivOfIso e' ⊤).toEquiv
  exact EΓ.surjective.nontrivial

/-- If all original sections vanish doubly at one closed point, restriction of
the pulled-back system to the nonempty exceptional divisor cannot be onto. -/
theorem pointDoubleBase_restriction_not_surjective {X : Scheme.{u}} [IsNormal X]
    [IsNoetherian X] [IsIntegral X] (x : X) (hx : IsClosed ({x} : Set X))
    (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H] :
    let I := Scheme.IdealSheafData.vanishingIdeal (⟨{x},hx⟩ : Closeds X)
    let E := exceptionalIdeal I
    let B := (Scheme.Modules.pullback (blowUpToBase I)).obj H
    I ≠ ⊥ → Nonempty E.subscheme → (∀ a : Γ(H,⊤), zeroScheme X H a ≤ I^2) →
      ¬ Function.Surjective (pullbackGlobalSections E.subschemeι B) := by
  intro I E B pos nonempty base onto
  let f := blowUpToBase I
  letI : IsIso f.c := isIso_c_blowUpToBase_of_isNormal I pos
  letI := isInvertible_pullbackObj f H
  have inE : fixedCompleteBaseIdeal B ≤ E := by
    rw [fixedCompleteBaseIdeal_pullback_eq f H]
    apply Scheme.IdealSheafData.comap_mono f
    exact (iSup_le base).trans (by simpa only [pow_one] using
      Stacks.Thickenings.idealSheaf_pow_le_pow_right (I := I) (show 1 ≤ 2 by decide))
  letI := pointExceptionalRestriction_nontrivial x hx H nonempty
  obtain ⟨z,nz⟩ := exists_ne (0 : Γ((Scheme.Modules.pullback E.subschemeι).obj B,⊤))
  obtain ⟨a,rfl⟩ := onto z
  apply nz
  rw [pullbackSection_eq_zero_iff_factorsThrough_zeroScheme, factorsThrough_ideal_iff_ideal_le_ker, E.ker_subschemeι]
  exact (le_iSup (zeroScheme _ B) a).trans inE

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace
open Stacks.SheafOfModules (pullbackPicardHom pullbackPicardHom_picardClass)
open Stacks.NonvanishingOpen (nonvanishingOpen)
universe u
namespace FanoThreefolds.PanelE

attribute [local instance] recognitionDivisorInvertible
@[instance_reducible] noncomputable local instance pointObstructionTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem pointTensorClass {X : Scheme.{u}} (P Q R : X.Modules)
    [Stacks.Ample.IsInvertibleModule X P] [Stacks.Ample.IsInvertibleModule X Q]
    [Stacks.Ample.IsInvertibleModule X R] (e : P ⊗ Q ≅ R) :
    pointLineClass P + pointLineClass Q = pointLineClass R :=
  (Stacks.SheafOfModules.picardClass_schemeTensor X P Q _ _).symm.trans
    ((X.picardClass_eq_iff _ _ _ _).2 ⟨e⟩)

private theorem pointTensorIso {X : Scheme.{u}} (P Q R : X.Modules)
    [Stacks.Ample.IsInvertibleModule X P] [Stacks.Ample.IsInvertibleModule X Q]
    [Stacks.Ample.IsInvertibleModule X R] (h : pointLineClass P + pointLineClass Q = pointLineClass R) :
    Nonempty (P ⊗ Q ≅ R) :=
  (X.picardClass_eq_iff _ _ _ _).1 ((Stacks.SheafOfModules.picardClass_schemeTensor X P Q _ _).trans h)

private theorem pointTensorCancel {X : Scheme.{u}} (P Q : X.Modules)
    [Stacks.Ample.IsInvertibleModule X P] [Stacks.Ample.IsInvertibleModule X Q]
    (e : P ⊗ Q ≅ SheafOfModules.unit X.ringCatSheaf) :
    pointLineClass Q = -pointLineClass P := by
  have h : pointLineClass P + pointLineClass Q = 0 :=
    (Stacks.SheafOfModules.picardClass_schemeTensor X P Q _ _).symm.trans
      ((X.picardClass_eq_zero_iff _ _).2 ⟨e⟩)
  exact (eq_sub_of_add_eq ((add_comm _ _).trans h)).trans (zero_sub _)

private theorem pointCanonLine {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
    [v : IsProjectiveVariety k s] [Smooth s] (dim : topologicalKrullDim X = 3) :
    Stacks.Ample.IsInvertibleModule X (canonicalBundle s) := by
  letI := v.toIsVariety
  letI := MMP.Intersection.smoothOfRelativeDimension_of_isVariety s 3 dim
  exact Stacks.Discriminant.isInvertible_relativeDifferentialForms s 3

/-- On the blowup of a doubled anticanonical base point a nef twice-divided
residual would force surjectivity onto the exceptional divisor, by Kodaira
vanishing with the actual discrepancy two. -/
theorem pointNefResidual_impossible
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [v : IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3) (x : X) (closed : IsClosed ({x} : Set X)) :
    let H := sheafDual (canonicalBundle s)
    letI := PanelG.threefoldAnticanonicalInvertible s dim
    let I := Scheme.IdealSheafData.vanishingIdeal (⟨{x},closed⟩ : Closeds X)
    let f := blowUpToBase I
    let E := exceptionalIdeal I
    Scheme.Modules.IsAmple X H → (∀ a : Γ(H,⊤), zeroScheme X H a ≤ I^2) →
    ∀ (N : (blowUp I).Modules) (hN : Stacks.Ample.IsInvertibleModule (blowUp I) N),
      letI := hN
      (N ⊗ Stacks.Divisors.divisorSheaf (E^2) ≅ (Scheme.Modules.pullback f).obj H) →
      ¬ MMP.Mori.IsNef k (f ≫ s) N := by
  let H := sheafDual (canonicalBundle s)
  letI := PanelG.threefoldAnticanonicalInvertible s dim
  let I := Scheme.IdealSheafData.vanishingIdeal (⟨{x},closed⟩ : Closeds X)
  let f := blowUpToBase I
  let W := blowUp I
  let E := exceptionalIdeal I
  refine fun amp base N hN => ?_
  letI := hN
  refine fun iso nef => ?_
  letI : IsIntegral X := v.toIsVariety.toIsIntegral
  letI : IsNormal X := isNormal_of_isRegular X (isRegular_of_smooth_over_field s)
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
  letI : IsNoetherian X := {}
  obtain ⟨hw,sm,dimW,can⟩ := pointBlowupCanonical s dim x closed
  letI : IsProjectiveVariety k (f ≫ s) := hw
  letI : Smooth (f ≫ s) := sm
  have ⟨hn,ei⟩ := pointBlowupExceptionalIntegral s dim x closed
  letI : IsIntegral E.subscheme := ei
  letI : Stacks.Divisors.IsEffectiveCartierDivisor E := Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal I
  letI : Stacks.Divisors.IsEffectiveCartierDivisor (E^2) := Stacks.Divisors.isEffectiveCartierDivisor_pow inferInstance 2
  let T := blowUpTwist I 1
  let D := Stacks.Divisors.divisorSheaf E
  let D₂ := Stacks.Divisors.divisorSheaf (E^2)
  let B := (Scheme.Modules.pullback f).obj H
  let K := canonicalBundle s
  let K' := canonicalBundle (f ≫ s)
  let Z := (Scheme.Modules.pullback f).obj K
  letI := pointCanonLine s dim
  letI := pointCanonLine (f ≫ s) dimW
  letI := isInvertibleModule_blowUpTwist I 1
  letI := isInvertible_pullbackObj f H
  letI := isInvertible_pullbackObj f K
  letI : Stacks.Ample.IsInvertibleModule W D := Stacks.Divisors.isInvertible_divisorSheaf E
  letI : Stacks.Ample.IsInvertibleModule W D₂ := Stacks.Divisors.isInvertible_divisorSheaf (E^2)
  have dualD : T ⊗ D ≅ SheafOfModules.unit W.ringCatSheaf :=
    whiskerRightIso (twistOneIsoExceptionalIdealModule I) D ≪≫ Stacks.Divisors.invertibleSheafPairing' E
  have negD := pointTensorCancel T D dualD
  have square : D ⊗ D ≅ D₂ := Stacks.Divisors.invertibleSheafSumIso E E ≪≫
    eqToIso (congrArg Stacks.Divisors.divisorSheaf (pow_two E).symm)
  have sqD := pointTensorClass D D D₂ square
  have sumN := pointTensorClass N D₂ B iso
  letI : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 K :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 (pointCanonLine s dim)
  have eval : H ⊗ K ≅ SheafOfModules.unit X.ringCatSheaf :=
    @asIso _ _ _ _ (Stacks.SheafOfModules.evaluation X.presheaf X.ringCatSheaf.2 K)
      (Stacks.SheafOfModules.Invertible.isIso_evaluation X.presheaf X.ringCatSheaf.2 K)
  have negK := pointTensorCancel H K eval
  have b : pointLineClass B = pullbackPicardHom f (pointLineClass H) := (pullbackPicardHom_picardClass f H _).symm
  have z : pointLineClass Z = -pointLineClass B := by
    calc
      pointLineClass Z = pullbackPicardHom f (pointLineClass K) := pullbackClassOfLine f K
      _ = pullbackPicardHom f (-pointLineClass H) := congrArg (pullbackPicardHom f) negK
      _ = -pointLineClass B := (map_neg _ _).trans (congrArg Neg.neg b.symm)
  have c : pointLineClass Z + pointLineClass D₂ = pointLineClass K' :=
    pointTensorClass Z D₂ K' (whiskerLeftIso Z square.symm ≪≫ can.some.symm)
  let L := picardRep ((2:ℤ) • pointLineClass B + (3:ℤ) • pointLineClass T)
  let M := picardRep (pointLineClass B + pointLineClass T)
  letI : Stacks.Ample.IsInvertibleModule W L := isInvertible_picardRep _
  letI : Stacks.Ample.IsInvertibleModule W M := isInvertible_picardRep _
  have hL : pointLineClass L = (2:ℤ) • pointLineClass B + (3:ℤ) • pointLineClass T := picardClass_picardRep _
  have hM : pointLineClass M = pointLineClass B + pointLineClass T := picardClass_picardRep _
  have rn : pointLineClass N = pullbackPicardHom f (pointLineClass H) + (2:ℤ) • pointLineClass T := by
    rw [←b,←sumN,←sqD,negD]
    abel
  have finite : I.IsFiniteType := fun U => by
    letI := IsLocallyNoetherian.component_noetherian U
    exact Ideal.fg_of_isNoetherianRing _
  have ample := pointAdjointAmple s f T H N L (isRelativelyAmple_blowUpTwist I finite) amp nef rn (hL.trans (by rw [b]))
  have canM : Nonempty (K' ⊗ L ≅ M) := by
    apply pointTensorIso
    rw [hL,hM,←c,z,←sqD,negD]
    abel
  have van := recognitionCanonicalTwistVanishing (f ≫ s) dimW L
    ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple W L).1 ample) canM.some 1 (by decide)
  have mD : Nonempty (M ⊗ D ≅ B) := by
    apply pointTensorIso
    rw [hM,negD]
    abel
  exact pointDoubleBase_restriction_not_surjective x closed H hn inferInstance base
    (pointCartierRestriction_of_vanishing (f ≫ s) E M B mD.some van)

/-- A doubled closed base point lies on an actual fixed integral curve. On
the detecting curve in the blowup, the original polarization has positive
degree strictly smaller than twice the exceptional degree. -/
theorem anticanonicalDoublePoint_fixedCurveThrough
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [v : IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3) (x : X) (closed : IsClosed ({x} : Set X)) :
    let H := sheafDual (canonicalBundle s)
    letI inv := PanelG.threefoldAnticanonicalInvertible s dim
    let h := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ H).2 inv
    let I := Scheme.IdealSheafData.vanishingIdeal (⟨{x},closed⟩ : Closeds X)
    let f := blowUpToBase I
    let U := ⨆ a : Γ(H,⊤), nonvanishingOpen X H a
    Scheme.Modules.IsAmple X H → MMP.Mori.picardNumber s = 1 →
    IsGreatest {r : ℤ | 0 < r ∧ ∃ c : X.picardGroup, X.picardClass H h = r • c} 1 →
    (∀ a : Γ(H,⊤), zeroScheme X H a ≤ I^2) →
    ∃ (C : Scheme.{u}) (i : C ⟶ blowUp I) (_ : IsClosedImmersion i) (_ : IsIntegral C)
        (proper : IsProper (i ≫ f ≫ s)) (d : topologicalKrullDim C = 1),
      let φ := i ≫ f
      letI : IsProper (φ ≫ s) := by simpa only [φ, Category.assoc] using proper
      IsIntegral φ.image ∧ topologicalKrullDim φ.image = 1 ∧
      (φ.ker.support : Set X) ⊆ (U : Set X)ᶜ ∧ (∃ y : C, φ y = x) ∧
      0 < MMP.Mori.degreeOn k s φ d.le H ∧
        MMP.Mori.degreeOn k s φ d.le H < 2 * MMP.Mori.degreeOn k (f ≫ s) i d.le
          (Stacks.Divisors.divisorSheaf (exceptionalIdeal I)) := by
  let H := sheafDual (canonicalBundle s)
  letI := PanelG.threefoldAnticanonicalInvertible s dim
  let I := Scheme.IdealSheafData.vanishingIdeal (⟨{x},closed⟩ : Closeds X)
  let f := blowUpToBase I
  refine fun amp rho idx base => ?_
  letI : IsIntegral X := v.toIsVariety.toIsIntegral
  letI : IsNormal X := isNormal_of_isRegular X (isRegular_of_smooth_over_field s)
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
  letI : IsNoetherian X := {}
  obtain ⟨t,_,nz,_⟩ := exists_anticanonicalRegularPair s dim amp rho idx
  obtain ⟨N,hN,e,bij⟩ := residualDoubleBlowup_sections H (t.eval (op ⊤)) nz I base
  letI := hN
  classical
  by_contra missing
  apply pointNefResidual_impossible s dim x closed amp base N hN e
  intro C i hi hC hp d
  by_contra! neg
  let μ := fixedResidualMultiply N ((exceptionalIdeal I)^2) ≫ e.hom
  have lifts (a : Γ(H,⊤)) : ∃ b : Γ(N,⊤), μ.app ⊤ b = pullbackGlobalSections f H a :=
    bij.surjective _
  obtain ⟨integral,dimension,fixed,⟨y,hy⟩,pos,bound⟩ :=
    residualDouble_negative_curve_fixed_image s I H amp N e μ lifts i d neg
  have supp : (I.support : Set X) = {x} := Scheme.IdealSheafData.coe_support_vanishingIdeal _
  exact missing ⟨C,i,hi,hC,hp,d,integral,dimension,fixed,⟨y,Set.mem_singleton_iff.mp (supp.subset hy)⟩,pos,bound⟩

/-- Failure of generation of the original anticanonical system forces a genuine
fixed integral curve. The finite original base alternative has been excluded. -/
theorem anticanonicalFailure_hasFixedCurve
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s] (dim : topologicalKrullDim X = 3) :
    let H := sheafDual (canonicalBundle s)
    letI inv := PanelG.threefoldAnticanonicalInvertible s dim
    let h := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ H).2 inv
    let U := ⨆ a : Γ(H,⊤), nonvanishingOpen X H a
    Scheme.Modules.IsAmple X H → MMP.Mori.picardNumber s = 1 →
    IsGreatest {r : ℤ | 0 < r ∧ ∃ e : X.picardGroup, X.picardClass H h = r • e} 1 →
    ¬ Stacks.ProjectiveFromSections.GeneratesStalks (id : Γ(H,⊤) → Γ(H,⊤)) →
    ∃ C : X.IdealSheafData, IsIntegral C.subscheme ∧ topologicalKrullDim C.subscheme = 1 ∧
      (C.support : Set X) ⊆ (U : Set X)ᶜ := by
  let H := sheafDual (canonicalBundle s)
  letI := PanelG.threefoldAnticanonicalInvertible s dim
  refine fun amp rho idx fail => ?_
  by_contra none
  rcases anticanonicalFailure_fixedCurve_or_allSecondOrder s dim amp rho idx fail with curve|⟨x,hx,_,base⟩
  · exact none curve
  · obtain ⟨N,hN,e,_,nef⟩ := anticanonicalDoubledPoint_has_nef_residual s dim amp rho idx none x hx base
    exact pointNefResidual_impossible s dim x hx amp base N hN e nef

end FanoThreefolds.PanelE

end

