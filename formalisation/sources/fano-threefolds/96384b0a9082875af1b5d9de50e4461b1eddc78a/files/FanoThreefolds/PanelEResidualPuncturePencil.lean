import FanoThreefolds.PanelEResidualRegularFirstMember
import StacksFrontier.AlgebraicGeometry.NodalContraction.ExceptionalStalk
import StacksFrontier.AlgebraicGeometry.Picard.SmoothCurveLocalDimension
import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.QuadraticTransformations.PointBlowupChainDominating
import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.QuadraticTransformations.ProperBirationalPointBlowups
import StacksFrontier.AlgebraicGeometry.Variety.Curve.ModificationCurve

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.ResolutionOfSurfaces
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u
namespace FanoThreefolds.PanelE

private theorem closed_regularPuncture {S : Scheme.{u}} [JacobsonSpace S]
    (U : S.Opens) (fin : ((U : Set S)ᶜ).Finite) (x : S) (hx : x ∉ U) :
    IsClosed ({x} : Set S) := by
  let T : Set S := (U : Set S)ᶜ
  have cl : IsClosed T := U.isOpen.isClosed_compl
  letI : Finite T := fin.to_subtype
  letI : JacobsonSpace T := JacobsonSpace.of_isClosedEmbedding cl.isClosedEmbedding_subtypeVal
  letI : DiscreteTopology T := JacobsonSpace.discreteTopology (Set.toFinite _)
  let z : T := ⟨x,hx⟩
  simpa only [Set.image_singleton] using
    cl.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_discrete ({z} : Set T))

private theorem residual_closed_stalk_dimension {k : Type u} [Field k]
    {S : Scheme.{u}} [IsIntegral S] (p : S ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    (ds : topologicalKrullDim S = 2) (x : S) (closed : IsClosed ({x} : Set S)) :
    ringKrullDim (S.presheaf.stalk x) = 2 :=
  (topologicalKrullDimAt_eq_ringKrullDim_stalk_of_closed_point p x closed).symm.trans
    ((topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k S p x).symm.trans ds)

/-- A chain supported on regular points preserves the structure-sheaf vanishing.
Only points above the allowed centres are required to have regular local rings. -/
theorem residualRegularPunctures_chain {k : Type u} [Field k]
    {S : Scheme.{u}} [IsIntegral S] (p : S ⟶ Spec (.of k)) [IsProper p]
    (ds : topologicalKrullDim S = 2)
    (van : IsZeroFirstStructureSheafCohomology S)
    {T : Set S} (reg : ∀ x ∈ T, IsRegularLocalRing (S.presheaf.stalk x))
    {Z : Scheme.{u}} {b : Z ⟶ S} (chain : PointBlowupChain S T Z b) :
    IsIntegral Z ∧ IsProper b ∧ Surjective b ∧ topologicalKrullDim Z = 2 ∧
      IsZeroFirstStructureSheafCohomology Z ∧
      ∀ z : Z, b z ∈ T → IsRegularLocalRing (Z.presheaf.stalk z) := by
  induction chain with
  | refl => exact ⟨inferInstance,inferInstance,inferInstance,ds,van,reg⟩
  | @step W f prev w closed hw ih =>
    obtain ⟨integral,proper,surjective,dim,zero,regular⟩ := ih
    letI : IsIntegral W := integral
    letI : IsProper f := proper
    letI : Surjective f := surjective
    letI : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian (f ≫ p)
    let I := Scheme.IdealSheafData.vanishingIdeal (⟨{w},closed⟩ : Closeds W)
    let π := blowUpToBase I
    have hi : I ≠ ⊥ := vanishingIdeal_singleton_ne_bot dim w closed
    letI : IsIntegral (blowUp I) := isIntegral_blowUp I hi
    letI : IsProper π := isProper_blowUpToBase I
    have bir : IsBirational π := isBirational_blowUpToBase I hi
    letI : IsDominant π := bir.isDominant
    have dw := residual_closed_stalk_dimension (f ≫ p) dim w closed
    have rw' := regular w hw
    refine ⟨inferInstance,inferInstanceAs (IsProper (π ≫ f)),
      inferInstanceAs (Surjective (π ≫ f)),
      (bir.topologicalKrullDim_eq_of_isClosedMap π.isClosedMap).trans dim,
      isZeroFirstStructureSheafCohomology_blowUp_of_isRegularLocalRing w closed rw' dw zero,?_⟩
    intro z hz
    exact isRegularLocalRing_stalk_blowUp_of_isRegularLocalRing_stalk_blowUpToBase
      I w closed rfl rw' dw z (regular (π z) hz)

private theorem pointChainResolverAtRegularPunctures
    {k : Type u} [Field k] {S Y : Scheme.{u}} [S.Over (Spec (.of k))]
    [Y.Over (Spec (.of k))] [IsIntegral S] [IsProper (S ↘ Spec (.of k))]
    [IsProper (Y ↘ Spec (.of k))] (ds : topologicalKrullDim S = 2)
    (f : S.PartialMap Y) [f.IsOver (Spec (.of k))]
    (fin : ((f.domain : Set S)ᶜ).Finite)
    (reg : ∀ x ∉ f.domain, IsRegularLocalRing (S.presheaf.stalk x)) :
    ∃ (Z : Scheme.{u}) (b : Z ⟶ S) (g : Z ⟶ Y),
      PointBlowupChain S ((f.domain : Set S)ᶜ) Z b ∧
      g ≫ (Y ↘ Spec (.of k)) = b ≫ (S ↘ Spec (.of k)) ∧
      pullback.fst b f.domain.ι ≫ g = pullback.snd b f.domain.ι ≫ f.hom := by
  classical
  let p := S ↘ Spec (.of k)
  letI : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian p
  letI : CompactSpace S := QuasiCompact.compactSpace_of_compactSpace p
  letI : IsNoetherian S := {}
  letI : JacobsonSpace S := LocallyOfFiniteType.jacobsonSpace p
  let T := fin.toFinset
  have ht : (T : Set S) = (f.domain : Set S)ᶜ := fin.coe_toFinset
  have hu : (f.domain : Set S) = (T : Set S)ᶜ := by rw [ht,compl_compl]
  have out (x : S) (hx : x ∈ T) : x ∉ f.domain := by
    have hx' : x ∈ (T : Set S) := hx
    rw [ht] at hx'
    exact hx'
  have cl (x : S) (hx : x ∈ T) : IsClosed ({x} : Set S) :=
    closed_regularPuncture f.domain fin x (out x hx)
  obtain ⟨W,q,g,proper,overK,iso,agree⟩ :=
    Stacks.Divisors.exists_proper_modification_resolving_partialMap (S := Spec (.of k)) f
  letI : IsProper q := proper
  let θ := pullbackRestrictIsoRestrict q f.domain
  have compIso : IsIso (θ.hom ≫ q ∣_ f.domain) := by
    change IsIso ((pullbackRestrictIsoRestrict q f.domain).hom ≫ q ∣_ f.domain)
    rw [pullbackRestrictIsoRestrict_hom_morphismRestrict]
    exact iso
  letI : IsIso (q ∣_ f.domain) := IsIso.of_isIso_comp_left θ.hom (q ∣_ f.domain)
  obtain ⟨Z,b,chain,w,wb⟩ := exists_pointBlowupChain_factorization_of_isProper T f.domain
    hu cl (fun x hx => reg x (out x hx))
    (fun x hx => residual_closed_stalk_dimension p ds x (cl x hx)) q
  refine ⟨Z,b,w ≫ g,ht ▸ chain,?_,?_⟩
  · rw [Category.assoc,overK,← Category.assoc,wb]
  · have cond : (pullback.fst b f.domain.ι ≫ w) ≫ q = pullback.snd b f.domain.ι ≫ f.domain.ι := by
      rw [Category.assoc,wb,pullback.condition]
    let m : pullback b f.domain.ι ⟶ pullback q f.domain.ι :=
      pullback.lift (pullback.fst b f.domain.ι ≫ w) (pullback.snd b f.domain.ι) cond
    have mf : m ≫ pullback.fst q f.domain.ι = pullback.fst b f.domain.ι ≫ w := pullback.lift_fst _ _ _
    have ms : m ≫ pullback.snd q f.domain.ι = pullback.snd b f.domain.ι := pullback.lift_snd _ _ _
    calc
      pullback.fst b f.domain.ι ≫ w ≫ g = (m ≫ pullback.fst q f.domain.ι) ≫ g := by rw [mf,Category.assoc]
      _ = (m ≫ pullback.snd q f.domain.ι) ≫ f.hom := by simp only [Category.assoc,agree]
      _ = pullback.snd b f.domain.ι ≫ f.hom := by rw [ms]

/-- A dominant original-field rational curve map on a proper integral surface with
vanishing H¹, defined away from finitely many regular points, resolves to a
connected projective-line pencil. The chain is an isomorphism over the supplied
domain and the projective-line factorization agrees with the supplied map there. -/
theorem residualRationalCurveMap_regularPunctures_to_projectiveLine
    {k : Type u} [Field k] [IsAlgClosed k] {S Y : Scheme.{u}}
    [S.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    [IsIntegral S] [IsProper (S ↘ Spec (.of k))]
    [IsProper (Y ↘ Spec (.of k))] (ds : topologicalKrullDim S = 2)
    (van : Subsingleton (cohomologyOverField k (S ↘ Spec (.of k)) (SheafOfModules.unit S.ringCatSheaf) 1))
    (dy : topologicalKrullDim Y = 1) (f : S.PartialMap Y)
    [f.IsOver (Spec (.of k))] [IsDominant f.hom]
    (fin : ((f.domain : Set S)ᶜ).Finite)
    (reg : ∀ x ∉ f.domain, IsRegularLocalRing (S.presheaf.stalk x)) :
    ∃ (Z : Scheme.{u}) (b : Z ⟶ S) (h : Z ⟶ AlgebraicGeometry.Proj (polyGrading k 1))
      (a : AlgebraicGeometry.Proj (polyGrading k 1) ⟶ Y),
      PointBlowupChain S ((f.domain : Set S)ᶜ) Z b ∧ IsIso (pullback.snd b f.domain.ι) ∧
      IsIntegral Z ∧ IsProper b ∧ Surjective b ∧ topologicalKrullDim Z = 2 ∧
      h ≫ projToSpecCoeff k 1 = b ≫ S ↘ Spec (.of k) ∧ a ≫ Y ↘ Spec (.of k) = projToSpecCoeff k 1 ∧
      IsProper h ∧ Surjective h ∧ IsIso h.c ∧ IsFinite a ∧
      pullback.fst b f.domain.ι ≫ h ≫ a = pullback.snd b f.domain.ι ≫ f.hom := by
  let p := S ↘ Spec (.of k)
  let q := Y ↘ Spec (.of k)
  obtain ⟨Z,b,g,chain,overK,agree⟩ := pointChainResolverAtRegularPunctures (k := k) ds f fin reg
  obtain ⟨integral,properB,surB,dim,zero,_⟩ := residualRegularPunctures_chain p ds
    ((subsingleton_firstCohomologyAsBaseModule_iff S p).1 van) reg chain
  letI : IsIntegral Z := integral
  letI : IsProper b := properB
  letI : Surjective b := surB
  letI : IsVariety k (b ≫ p) := { toIsIntegral := integral }
  letI : IsProper (g ≫ q) := overK ▸ (inferInstance : IsProper (b ≫ p))
  letI : IsProper g := IsProper.of_comp g q
  letI : IsDominant (pullback.fst b f.domain.ι ≫ g) :=
    agree ▸ (inferInstance : IsDominant (pullback.snd b f.domain.ι ≫ f.hom))
  letI : IsDominant g := IsDominant.of_comp (pullback.fst b f.domain.ι) g
  obtain ⟨h,a,factor,triH,triA,properH,surH,isoH,finiteA⟩ :=
    residualCurveMap_factors_projectiveLine (b ≫ p) q dy g overK
      ((subsingleton_firstCohomologyAsBaseModule_iff Z (b ≫ p)).2 zero)
  exact ⟨Z,b,h,a,chain,residualResolution_iso_over_domain f.domain chain,integral,properB,surB,dim,
    triH,triA,properH,surH,isoH,finiteA,factor ▸ agree⟩

end FanoThreefolds.PanelE
