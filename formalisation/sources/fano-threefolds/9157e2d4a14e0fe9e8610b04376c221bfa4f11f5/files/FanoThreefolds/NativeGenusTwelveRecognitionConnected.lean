import FanoThreefolds.NativeGenusTwelveRecognitionIncidence
import FanoThreefolds.NativeGenusTwelveConstructionFibreIntegral

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open AlgebraicGeometry.ProperFlatFibreEulerCharacteristic
open FanoThreefolds.PanelE.API20261208 FanoThreefolds.PanelF.Claude20261208
open FanoThreefolds.PanelE.Claude20261209.GenusEight.Locus
open FanoThreefolds.PanelE.API20261208.GenusEight.Jets (Full)
open MvPolynomial
universe u

namespace FanoThreefolds.PanelE.GenusTwelveRecognition.Incidence
noncomputable section
open GenusTwelve GenusTwelve.Existence
attribute [local instance] MvPolynomial.gradedAlgebra

section Comparison

variable {k K : Type u} [Field k] [IsAlgClosed k] [Field K]
    {Y S X Z : Scheme.{u}} {f : Y ⟶ S} {p : Spec (.of k) ⟶ S} {a : X ⟶ Y}
    {s : X ⟶ Spec (.of k)} {q : Spec (.of K) ⟶ S} {b : Z ⟶ Y} {g : Z ⟶ Spec (.of K)}

private theorem open_of_smooth {A C : Scheme.{u}} (g : A ⟶ C) [Smooth g] :
    IsOpenMap g := by
  have flat : Flat g := by
    constructor
    intro U hU V hV e
    exact (g.smooth_appLE hU hV e).flat
  have fp : LocallyOfFinitePresentation g := by
    constructor
    intro U hU V hV e
    exact (g.smooth_appLE hU hV e).finitePresentation
  exact @Scheme.Hom.isOpenMap A C g (@UniversallyOpen.of_flat A C g flat fp)

/-- In a smooth proper family, any field-valued generalization of a marked
integral fibre has precisely the constants of its field of definition. -/
private theorem moving_constants [IsProper f] [Smooth f] [IsIntegral X]
    (sq : IsPullback a s f p) (other : IsPullback b g f q)
    (spec : q (IsLocalRing.closedPoint K) ⤳ p (IsLocalRing.closedPoint k)) :
    Nonempty Z ∧ IsIso ((Scheme.ΓSpecIso (.of K)).inv ≫ g.appTop) := by
  let O := SheafOfModules.unit Y.ringCatSheaf
  let ff := isFlatFamily_of_isInvertible₃₆ f (finitePresentation_of_isProper₃₆ f) O
    (Stacks.SheafOfModules.isInvertible_unit Y.presheaf Y.ringCatIsSheaf)
  let y := p (IsLocalRing.closedPoint k)
  let η := q (IsLocalRing.closedPoint K)
  letI : IsProper s := MorphismProperty.of_isPullback (P := @IsProper) sq inferInstance
  have one : FibreBetti.fibreBetti f O 0 y = 1 :=
    (fibreBetti_fieldPoint₃₆ ff p s a sq 0 (IsLocalRing.closedPoint k)).trans
      ((finrank_cohomologyOverField_congr₃₇ s (pullbackObjUnitIsoUnit a) 0).trans
        (recognitionConstantRank s))
  letI := ff.isFinitePresentation
  have usc := (FibreBetti.fibreBetti_baseChange_upperSemicontinuous_isLocallyConstructible f
    ff.finitePresentation O ff.isFlatOver 0).2.1
  obtain ⟨U,hu,opn,mem⟩ := eventually_nhds_iff.mp
    (usc y 2 (show FibreBetti.fibreBetti f O 0 y < 2 by rw [one]; decide))
  have bound : FibreBetti.fibreBetti f O 0 η < 2 := hu η (spec.mem_open opn mem)
  have cmp : FibreBetti.fibreBetti f O 0 η = Module.finrank K
      (cohomologyOverField K g (SheafOfModules.unit Z.ringCatSheaf) 0) :=
    (fibreBetti_fieldPoint₃₆ ff q g b other 0 (IsLocalRing.closedPoint K)).trans
      (finrank_cohomologyOverField_congr₃₇ g (pullbackObjUnitIsoUnit b) 0)
  have hit : y ∈ Set.range f := by
    refine ⟨a (genericPoint X),?_⟩
    rw [← Scheme.Hom.comp_apply,sq.w,Scheme.Hom.comp_apply]
    exact congrArg p (Subsingleton.elim _ _)
  obtain ⟨t,ht⟩ := spec.mem_open (open_of_smooth f).isOpen_range hit
  obtain ⟨z,-,-⟩ := Scheme.exists_preimage_of_isPullback other t (IsLocalRing.closedPoint K) ht
  letI : Nonempty Z := ⟨z⟩
  letI : IsProper g := MorphismProperty.of_isPullback (P := @IsProper) other inferInstance
  refine ⟨⟨z⟩,isIso_globalSections_of_finrank_cohomologyOverField_unit_zero_eq_one g ?_⟩
  rw [cmp] at bound
  exact Nat.le_antisymm (Nat.le_of_lt_succ bound)
    (finrank_cohomologyOverField_unit_zero_pos K g)

omit [IsAlgClosed k] in
private theorem restrict_fibre (sq : IsPullback a s f p) (U : S.Opens)
    (h : p (IsLocalRing.closedPoint k) ∈ U) :
    ∃ (r : Spec (.of k) ⟶ U.toScheme) (i : X ⟶ (f ⁻¹ᵁ U).toScheme),
      r ≫ U.ι = p ∧ IsPullback i s (f ∣_ U) r := by
  have inc : Set.range p ⊆ Set.range U.ι := by
    rintro _ ⟨z,rfl⟩
    have hz : p z ∈ U := (Subsingleton.elim z (IsLocalRing.closedPoint k)).symm ▸ h
    exact ⟨⟨_,hz⟩,rfl⟩
  let r := IsOpenImmersion.lift U.ι p inc
  have eq : r ≫ U.ι = p := IsOpenImmersion.lift_fac _ _ _
  let outer := (isPullback_morphismRestrict f U).flip
  have commute : a ≫ f = (s ≫ r) ≫ U.ι := by rw [Category.assoc,eq]; exact sq.w
  let i := outer.lift a (s ≫ r) commute
  have left : i ≫ (f ⁻¹ᵁ U).ι = a := outer.lift_fst _ _ _
  have right : i ≫ f ∣_ U = s ≫ r := outer.lift_snd _ _ _
  exact ⟨r,i,eq,IsPullback.of_right (h₁₂ := (f ⁻¹ᵁ U).ι) (h₂₂ := U.ι)
    (by rw [left,eq]; exact sq) right outer⟩

private theorem lifted_generic [IsIntegral S] (U : S.Opens) {T : Scheme.{u}}
    (l : T ⟶ U.toScheme) (r : T ⟶ S) (e : l ≫ U.ι = r)
    (gen : ∀ x : T, r x = genericPoint S) (x : T) (y : U.toScheme) :
    l x ⤳ y := by
  apply U.ι.isOpenEmbedding.isInducing.specializes_iff.mp
  rw [← Scheme.Hom.comp_apply,e,gen]
  exact genericPoint_specializes _

/-- Only the restricted family must be smooth. In particular this argument
does not impose a flatness assumption at the fibre whose connectedness is sought. -/
private theorem stein [IsProper f] [IsIntegral Y] [IsIntegral S] [AlgebraicGeometry.IsNormal S]
    [IsIntegral X] (sq : IsPullback a s f p) (U : S.Opens)
    (hit : p (IsLocalRing.closedPoint k) ∈ U) [Smooth (f ∣_ U)] : GeometricallyConnected f := by
  let η := genericPoint S
  let r := S.fromSpecResidueField η
  let F := S.residueField η
  have gen (x : Spec (S.residueField η)) : r x = η := Scheme.fromSpecResidueField_apply η x
  have hη (x : Spec (S.residueField η)) : r x ∈ U := by
    rw [gen]
    exact (genericPoint_specializes (p (IsLocalRing.closedPoint k))).mem_open U.isOpen hit
  have big : IsPullback (f.fiberι η) (f.fiberToSpecResidueField η) f r :=
    IsPullback.of_hasPullback _ _
  obtain ⟨p',i,_,hp⟩ := restrict_fibre sq U hit
  obtain ⟨r',j,er,hr⟩ := restrict_fibre big U (hη (IsLocalRing.closedPoint F))
  have sp : r' (IsLocalRing.closedPoint F) ⤳ p' (IsLocalRing.closedPoint k) :=
    lifted_generic U r' r er gen (IsLocalRing.closedPoint F) (p' (IsLocalRing.closedPoint k))
  letI : IsProper (f ∣_ U) := inferInstance
  obtain ⟨somePoint,constants⟩ := moving_constants hp hr sp
  refine Stacks.SteinFactorization.geometricallyConnected_of_isNormal f ?_ constants
  intro t ht
  rw [genericPoints_eq_singleton,Set.mem_singleton_iff] at ht
  subst t
  obtain ⟨x⟩ := somePoint
  have overη : f (f.fiberι η x) = η := by
    rw [← Scheme.Hom.comp_apply,big.w,Scheme.Hom.comp_apply]
    exact Scheme.fromSpecResidueField_apply η _
  have specializes := (genericPoint_specializes (f.fiberι η x)).map f.continuous
  rw [overη] at specializes
  exact (specializes.antisymm (genericPoint_specializes _)).eq

end Comparison

variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]

/-- Every geometric fibre of the incidence projection is connected, even
when the nine defining equations are dependent somewhere. -/
theorem connected_family : GeometricallyConnected (Family.project (universal k)) := by
  let f := Family.project (universal k)
  let p := coefficientPoint k (referenceTuple k)
  let φ := eval₂Hom (algebraMap k k) (referenceTuple k)
  let j := Reference.inclusion k
  have onto : Function.Surjective φ :=
    fun y => ⟨C y,eval₂Hom_C (algebraMap k k) (referenceTuple k) y⟩
  have ker : j.ker = familyIdeal (mapNet φ (universal k)) := by
    dsimp only [φ]
    rw [specialize,netOf_referenceTuple]
    exact Reference.memberKer k
  obtain ⟨a,sq,_⟩ := Family.fibre (universal k) φ j ker
  letI : IsProper f := Family.proper _
  letI : LocallyOfFinitePresentation f := Family.presentation _
  let D := goodOpen f 3
  let U := avoidOpen f D
  have hit : p (IsLocalRing.closedPoint k) ∈ U := by
    letI := Reference.smooth_three k
    letI := SmoothOfRelativeDimension.smooth 3 (Reference.structureMap k)
    have full : ∀ c, Full (equations (mapNet φ (universal k)) c) := by
      dsimp only [φ]
      rw [specialize,netOf_referenceTuple]
      exact full_of_supplied (Reference.inclusion k) (Reference.net k)
        ((Reference.memberKer k).trans (familyIdeal_eq _)) (Reference.dimension k).le
    apply (mem_avoidOpen_iff f D _).mpr
    intro x hx
    obtain ⟨V,hV,sm⟩ := Family.smooth_near (universal k) φ onto full x hx
    exact mem_goodOpen f 3 sm hV
  letI := smoothOfRelativeDimension_goodOpen f 3
  letI : SmoothOfRelativeDimension 3 (f ∣_ U) :=
    smoothOfRelativeDimension_of_isPullback_avoid f (goodOpen f 3) 3 U.ι
      (fun z => z.2) (f ⁻¹ᵁ U).ι (f ∣_ U) (isPullback_morphismRestrict f U).flip
  letI : Smooth (f ∣_ U) := SmoothOfRelativeDimension.smooth 3 _
  letI := integral k
  letI := Reference.integral k
  letI : AlgebraicGeometry.IsNormal (Existence.Space k) :=
    isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed (MvPolynomial Index k))
  exact stein (f := f) (p := p) sq U hit

private theorem field_fibre {X S Y : Scheme.{u}} {f : X ⟶ S} [GeometricallyConnected f]
    {p : Spec (.of k) ⟶ S} {g : Y ⟶ Spec (.of k)} {a : Y ⟶ X}
    (sq : IsPullback a g f p) : ConnectedSpace Y := by
  apply (geometricallyConnected_iff_connectedSpace k g).1
  apply (GeometricallyConnected.iff_geometricallyConnected_fiber g).2
  intro x
  rw [geometricallyConnected_iff_numGeometricConnectedComponents_eq_one,
    numGeometricConnectedComponents_eq_of_isPullback f g a p sq,Function.comp_apply,
    ← geometricallyConnected_iff_numGeometricConnectedComponents_eq_one]
  exact (GeometricallyConnected.iff_geometricallyConnected_fiber f).1 inferInstance (p x)

variable {k}

/-- Connectedness of the entire scheme defined by the original three contractions.
No smoothness of the supplied net is required. -/
theorem connected (B : Net k) (good : Admissible B) : ConnectedSpace (Family.total B) := by
  let x : Index → k := fun z => B z.1 z.2.val.1 z.2.val.2
  have same : netOf x = B := by
    funext r
    ext i j
    rcases lt_trichotomy i j with h|h|h
    · simp [netOf,x,h]
    · subst j
      rw [diagonal_zero,good.1]
    · simp only [netOf,Matrix.of_apply,dite_eq_right (not_lt.mpr h.le),dite_eq_left h,x]
      exact (good.2.1 r i j).symm
  let φ := eval₂Hom (algebraMap k k) x
  have ker : (Family.embed B).ker = familyIdeal (mapNet φ (universal k)) := by
    dsimp only [φ]
    rw [specialize,same]
    exact (familyIdeal B).ker_subschemeι
  obtain ⟨a,sq,_⟩ := Family.fibre (universal k) φ (Family.embed B) ker
  letI := connected_family k
  exact field_fibre k sq

end
end FanoThreefolds.PanelE.GenusTwelveRecognition.Incidence
