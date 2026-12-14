import FanoThreefolds.NativeConnectedFamiliesTarget
import FanoThreefolds.NativeSpecialFamilyComparisonFamily
import FanoThreefolds.PanelEQuartic
import FanoThreefolds.PanelEGenusTwoSexticExistence
import FanoThreefolds.ClaudeGenusEightExistenceUnit04
import FanoThreefolds.CubicFamilyAssembly
import FanoThreefolds.SexticFamilyProof
import StacksFrontier.AlgebraicGeometry.Curves.InseparableGenusChangeCurveDimension

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelF.API20261208
universe u
namespace FanoThreefolds.PanelF.ConnectedFamilies
attribute [local instance] MvPolynomial.gradedAlgebra
open FanoThreefolds.PanelF.SpecialFamilyComparison
open FanoThreefolds.PanelE.SexticParameters (fullSmoothOpen smoothOpen_field_fibre)
noncomputable section

variable {k : Type u} [Field k]

abbrev model {n : ℕ} (I : (AlgebraicGeometry.Proj (polyGrading k n)).IdealSheafData) :
    SchemeOverField k :=
  ⟨I.subscheme,I.subschemeι ≫ projToSpecCoeff k n⟩

/-- Replace a chosen presentation by the closed subscheme with its literal kernel. -/
theorem Embedded.canonical {X : SchemeOverField k} {n : ℕ}
    {I : (AlgebraicGeometry.Proj (polyGrading k n)).IdealSheafData} (h : Embedded X n I) :
    OverIso X (model I) ∧ Smooth (model I).map ∧
      topologicalKrullDim (model I).obj = topologicalKrullDim X.obj := by
  obtain ⟨j,closed,base,ker,sm⟩ := h
  letI : IsClosedImmersion j := closed
  obtain ⟨e,eqn⟩ := PanelE.presentation_of_kernel j I ker
  have triangle : e.hom ≫ (I.subschemeι ≫ projToSpecCoeff k n) = X.map := by
    rw [← Category.assoc,eqn,base]
  have inv : e.inv ≫ X.map = I.subschemeι ≫ projToSpecCoeff k n :=
    e.inv_comp_eq.mpr triangle.symm
  letI := sm
  exact ⟨⟨e,triangle⟩,(congrArg Smooth inv).mp (inferInstanceAs (Smooth (e.inv ≫ X.map))),
    (IsHomeomorph.topologicalKrullDim_eq _ (Scheme.homeoOfIso e).isHomeomorph).symm⟩

section Families
variable {Y B : Scheme.{u}} {b : B ⟶ Spec (.of k)} {f : Y ⟶ B}
    [IrreducibleSpace B] [IsLocallyNoetherian B] [LocallyOfFiniteType b]
    [QuasiCompact b] [IsSeparated b] [IsProper f]

/-- A variant for families where the supplied model theorem itself gives dimension three. -/
theorem connect_smooth {U : B.Opens} (sm : Smooth (f ∣_ U))
    (models : ∀ p : Spec (.of k) ⟶ B, p ≫ b = 𝟙 _ → p (IsLocalRing.closedPoint k) ∈ U →
      ∃ W : SchemeOverField k, Presented f p W ∧ (Smooth W.map → FanoMember W))
    {X Z : SchemeOverField k} (mx : Marked b f U X) (mz : Marked b f U Z) :
    DeformationEquivalent X Z := by
  obtain ⟨p,hp,ex⟩ := mx.lift
  obtain ⟨q,hq,ez⟩ := mz.lift
  letI : Nonempty U.toScheme := ⟨p (IsLocalRing.closedPoint k)⟩
  letI : IrreducibleSpace U.toScheme := U.ι.isOpenEmbedding.irreducibleSpace
  have allFano (t : Spec (.of k) ⟶ U.toScheme) (ht : t ≫ U.ι ≫ b = 𝟙 _) :
      FanoMember (fiberObject (f ∣_ U) t) := by
    obtain ⟨W,m,good⟩ := models (t ≫ U.ι) ((Category.assoc _ _ _).trans ht)
      (t (IsLocalRing.closedPoint k)).2
    have small := m.restrict t rfl
    apply (fano_iso_compatibility _ _ small.iso).2
    obtain ⟨a,sq⟩ := small
    exact good (MorphismProperty.of_isPullback (P := @Smooth) sq sm)
  let D : FanoFamily U.toScheme (U.ι ≫ b) :=
    ⟨_,f ∣_ U,sm,inferInstance,allFano⟩
  exact deformation_family_membership _ _ ⟨U.toScheme,U.ι ≫ b,D,p,q,
    inferInstance,inferInstance,inferInstance,inferInstance,hp,hq,ex,ez⟩

variable [LocallyOfFinitePresentation f] [Flat f]

def SmoothMark (b : B ⟶ Spec (.of k)) (f : Y ⟶ B) (X : SchemeOverField k) : Prop :=
  ∃ p : Spec (.of k) ⟶ B, p ≫ b = 𝟙 _ ∧ Presented f p X ∧ Smooth X.map

theorem SmoothMark.marked {X : SchemeOverField k} (m : SmoothMark b f X) :
    Marked b f (fullSmoothOpen f) X := by
  obtain ⟨p,hp,⟨g,sq⟩,sm⟩ := m
  letI : LocallyOfFinitePresentation X.map :=
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) sq inferInstance
  exact ⟨p,hp,(smoothOpen_field_fibre f p g X.map sq).mpr sm,g,sq⟩

/-- The full smooth locus of a proper flat family contains all its marked smooth fibres. -/
theorem connect_flat
    (models : ∀ p : Spec (.of k) ⟶ B, p ≫ b = 𝟙 _ →
      ∃ W : SchemeOverField k, Presented f p W ∧ (Smooth W.map → FanoMember W))
    {X Z : SchemeOverField k} (mx : SmoothMark b f X) (mz : SmoothMark b f Z) :
    DeformationEquivalent X Z := by
  let U := fullSmoothOpen f
  have sm : Smooth (f ∣_ U) := by
    have hs := Scheme.Hom.smoothLocus_eq_preimage_of_isPullback
      (isPullback_morphismRestrict f U).flip (Or.inl (inferInstance : Flat f))
    rw [← Scheme.Hom.smoothLocus_eq_top_iff,hs]
    apply top_le_iff.mp
    intro x _
    change x.1 ∈ f.smoothLocus
    by_contra hn
    have bad : f x.1 ∉ f '' ((f.smoothLocus : Set Y)ᶜ) := x.2
    exact bad ⟨x.1,hn,rfl⟩
  exact connect_smooth sm (fun p hp _ => models p hp) mx.marked mz.marked

end Families

namespace Cubics
open FanoThreefolds.PanelB.CubicFamily

private theorem scalar_id (K : Type u) [Field K] : scalarStructure K K = 𝟙 _ := by
  rw [scalarStructure,← Spec.map_id,Spec.map_inj]
  ext a <;> rfl

private theorem mark (F : polyGrading k 4 3) (nz : F.val ≠ 0)
    (sm : Smooth (model (cubicIdeal k F)).map) :
    Marked (coefficientStructure k) (universalProjection k) (fullSmoothParameterOpen k)
      (model (cubicIdeal k F)) := by
  obtain ⟨a,ha⟩ := exists_nonzero_coefficient F nz
  obtain ⟨base,g,sq,_,_⟩ := prescribedPolynomialFiber k k F a ha
  exact ⟨parameterPoint k k F a ha,base.trans (scalar_id k),
    (parameter_mem_smooth_iff k F a ha).mpr sm,g,sq⟩

variable [IsAlgClosed k] [CharZero k]

private theorem fibres (p : Spec (.of k) ⟶ coefficientProjectiveSpace k)
    (hp : p ≫ coefficientStructure k = 𝟙 _) :
    ∃ W : SchemeOverField k, Presented (universalProjection k) p W ∧
      (SmoothOfRelativeDimension 3 W.map → FanoMember W) := by
  have base := hp.trans (scalar_id k).symm
  obtain ⟨F,nz,eqn⟩ := everyFieldSpecialization k k p base
  let I := cubicIdeal k F
  obtain ⟨g,sq⟩ := PanelE.Claude20261209.GenusEight.Ring.closed_square (universalIdeal k)
    (ambientFiberMap k k p base) I eqn
  refine ⟨model I,⟨g,sq.paste_vert (ambientFiberMap_cartesian k k base)⟩,?_⟩
  intro sm
  obtain ⟨v,s,_,dim,_,_,_,_,_,_,_,amp,_,_⟩ :=
    cubicThreefoldStatement_proved k _ I.subschemeι F nz I.ker_subschemeι
      (@SmoothOfRelativeDimension.smooth 3 _ _ _ sm)
  exact ⟨v,s,dim,amp⟩

theorem compare (X Z : SchemeOverField k) (hx : DegreeThree X) (hz : DegreeThree Z) :
    DeformationEquivalent X Z := by
  obtain ⟨F,nf,ex⟩ := hx
  obtain ⟨G,ng,ez⟩ := hz
  obtain ⟨e,sx,_⟩ := ex.canonical
  obtain ⟨i,sz,_⟩ := ez.canonical
  apply (deformation_iso_compatibility _ _ _ _ e i).2
  have mx := mark F nf sx
  have mz := mark G ng sz
  letI : Nonempty (coefficientProjectiveSpace k) := by
    obtain ⟨p,_⟩ := mx
    exact ⟨p (IsLocalRing.closedPoint k)⟩
  letI : IrreducibleSpace (coefficientProjectiveSpace k) :=
    AlgebraicGeometry.irreducibleSpace_proj_of_isDomain (coefficientGrading k)
  letI : IsSeparated (coefficientStructure k) := by unfold coefficientStructure; infer_instance
  letI : QuasiCompact (coefficientStructure k) := by unfold coefficientStructure; infer_instance
  exact connect (smoothDimension_over_fullSmoothParameterOpen k)
    (fun p hp _ => fibres p hp) mx mz

end Cubics

namespace Weighted
open FanoThreefolds.PanelB.DegreeOne MvPolynomial
attribute [local instance] MvPolynomial.weightedGradedAlgebra

abbrev cubicAxis (K : Type u) [Field K] :=
  (universalEquation K).polynomial.coeff (Finsupp.single (3 : Fin 5) 3)
abbrev squareAxis (K : Type u) [Field K] :=
  (universalEquation K).polynomial.coeff (Finsupp.single (4 : Fin 5) 2)
abbrev ChartRing (K : Type u) [Field K] :=
  Localization.Away (cubicAxis K * squareAxis K)
abbrev includeRing (K : Type u) [Field K] :=
  algebraMap (CoefficientRing K) (ChartRing K)
abbrev family (K : Type u) [Field K] := (universalEquation K).map (includeRing K)
abbrev baseMap (K : Type u) [Field K] : Spec (.of (ChartRing K)) ⟶ Spec (.of K) :=
  Spec.map (CommRingCat.ofHom (includeRing K)) ≫
    Spec.map (CommRingCat.ofHom (algebraMap K (CoefficientRing K)))
abbrev member (F : SexticEquation k) : SchemeOverField k := ⟨F.model,F.toSpec⟩

private theorem axis_ne_zero {i : Fin 5} {n : ℕ} (h : n * sexticWeights i = 6) :
    (universalEquation k).polynomial.coeff (Finsupp.single i n) ≠ 0 := by
  obtain ⟨d, hd⟩ := exists_sexticExponent (v := Finsupp.single i n) (by
    rw [Finsupp.weight_single, nsmul_eq_mul]
    exact h)
  rw [← hd, universalEquation_coeff]
  exact X_ne_zero d

private theorem presented (φ : ChartRing k →+* k) :
    Presented (family k).toSpec (Spec.map (CommRingCat.ofHom φ)) (member ((family k).map φ)) := by
  letI : Algebra (ChartRing k) k := φ.toAlgebra
  exact (family k).exists_cartesian_map k

private theorem value (F : SexticEquation k) (h : SexticAdmissible F) :
    SmoothMark (baseMap k) (family k).toSpec (member F) := by
  let c := fun d => F.polynomial.coeff (sexticExponentVector d)
  let φ : CoefficientRing k →+* k := (aeval c).toRingHom
  have eq : (universalEquation k).map φ = F := universalEquation_specializes F
  have mapped : MvPolynomial.map φ (universalEquation k).polynomial = F.polynomial :=
    congrArg SexticEquation.polynomial eq
  have ha : φ (cubicAxis k) ≠ 0 := by
    unfold cubicAxis
    rw [← MvPolynomial.coeff_map,mapped]
    exact h.1
  have hb : φ (squareAxis k) ≠ 0 := by
    unfold squareAxis
    rw [← MvPolynomial.coeff_map,mapped]
    exact h.2.1
  have unit : IsUnit (φ (cubicAxis k * squareAxis k)) := by
    rw [map_mul]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero ha hb)
  let θ : ChartRing k →+* k := IsLocalization.Away.lift (cubicAxis k * squareAxis k) unit
  have comp : θ.comp (includeRing k) = φ :=
    IsLocalization.Away.lift_comp (cubicAxis k * squareAxis k) unit
  have specialized : (family k).map θ = F := by
    have he : ∀ A B : SexticEquation k, A.polynomial = B.polynomial → A = B := by
      rintro ⟨a,ha'⟩ ⟨b,hb'⟩ hh
      cases (show a = b from hh)
      rfl
    apply he
    change MvPolynomial.map θ (MvPolynomial.map (includeRing k) (universalEquation k).polynomial) = _
    rw [MvPolynomial.map_map,comp,mapped]
  have fibre := presented θ
  rw [specialized] at fibre
  refine ⟨Spec.map (CommRingCat.ofHom θ),?_,fibre,h.2.2⟩
  rw [baseMap,← Category.assoc,← Spec.map_comp,← CommRingCat.ofHom_comp,comp,
    ← Spec.map_comp,← Spec.map_id,Spec.map_inj]
  ext a
  exact (aeval c).commutes a

private theorem unit_map {R S : Type u} [CommRing R] [CommRing S]
    (W : SexticEquation R) (φ : R →+* S) (d : Fin 5 →₀ ℕ)
    (u : IsUnit (φ (W.polynomial.coeff d))) :
    IsUnit ((W.map φ).polynomial.coeff d) := by
  change IsUnit ((MvPolynomial.map φ W.polynomial).coeff d)
  rwa [MvPolynomial.coeff_map]

set_option maxRecDepth 4096 in
private theorem first_unit :
    IsUnit ((family k).polynomial.coeff (Finsupp.single (3 : Fin 5) 3)) :=
  unit_map (universalEquation k) (includeRing k) (Finsupp.single (3 : Fin 5) 3)
    (IsLocalization.Away.isUnit_of_dvd (cubicAxis k * squareAxis k)
      (dvd_mul_right (cubicAxis k) (squareAxis k)))

set_option maxRecDepth 4096 in
private theorem last_unit :
    IsUnit ((family k).polynomial.coeff (Finsupp.single (4 : Fin 5) 2)) :=
  unit_map (universalEquation k) (includeRing k) (Finsupp.single (4 : Fin 5) 2)
    (IsLocalization.Away.isUnit_of_dvd (cubicAxis k * squareAxis k)
      (dvd_mul_left (squareAxis k) (cubicAxis k)))

variable [IsAlgClosed k] [CharZero k]

private theorem fibres {R : Type u} [CommRing R] (W : SexticEquation R)
    (a : IsUnit (W.polynomial.coeff (Finsupp.single (3 : Fin 5) 3)))
    (b : IsUnit (W.polynomial.coeff (Finsupp.single (4 : Fin 5) 2)))
    (p : Spec (.of k) ⟶ Spec (.of R)) :
    ∃ Z : SchemeOverField k, Presented W.toSpec p Z ∧
      (Smooth Z.map → FanoMember Z) := by
  let θ := (Spec.preimage p).hom
  let F := W.map θ
  have e : Spec.map (CommRingCat.ofHom θ) = p := Spec.map_preimage _
  have sq : Presented W.toSpec (Spec.map (CommRingCat.ofHom θ)) (member F) := by
    letI : Algebra R k := θ.toAlgebra
    exact W.exists_cartesian_map k
  rw [e] at sq
  refine ⟨member F,sq,?_⟩
  intro sm
  have h : SexticAdmissible F :=
    ⟨isUnit_iff_ne_zero.mp (unit_map W θ _ (a.map θ)),
     isUnit_iff_ne_zero.mp (unit_map W θ _ (b.map θ)),sm⟩
  obtain ⟨v,s,_,dim,_,_,_,_,_,_,_,amp,_⟩ := suppliedWeightedSexticStatement_proved k F h
  exact ⟨v,s,dim,amp⟩

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
/-- All smooth weighted sextics with the two stated nonzero coefficients are
marked on one flat chart of the universal family. -/
theorem compare (X Z : SchemeOverField k) (hx : DegreeOne X) (hz : DegreeOne Z) :
    DeformationEquivalent X Z := by
  obtain ⟨F,hf,e⟩ := hx
  obtain ⟨G,hg,i⟩ := hz
  apply (deformation_iso_compatibility X (member F) Z (member G) e i).2
  have ha : cubicAxis k ≠ 0 := axis_ne_zero (k := k) (i := 3) (n := 3) rfl
  have hb : squareAxis k ≠ 0 := axis_ne_zero (k := k) (i := 4) (n := 2) rfl
  letI : IsDomain (ChartRing k) := Localization.Away.isDomain (mul_ne_zero ha hb)
  letI : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k (CoefficientRing k)))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType k (CoefficientRing k))
  letI : IsOpenImmersion (Spec.map (CommRingCat.ofHom (includeRing k))) :=
    inferInstanceAs (IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (algebraMap (CoefficientRing k) (Localization.Away (cubicAxis k * squareAxis k))))))
  letI : LocallyOfFiniteType (baseMap k) := by unfold baseMap; infer_instance
  letI : IsSeparated (baseMap k) := by unfold baseMap; infer_instance
  letI : QuasiCompact (baseMap k) := by unfold baseMap; infer_instance
  letI : IsProper (family k).toSpec := (family k).isProper_toSpec
  letI : Flat (family k).toSpec := flat_of_unit_last (family k) (last_unit (k := k))
  letI : LocallyOfFinitePresentation (family k).toSpec :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  exact connect_flat (fun p _ => fibres (family k) (first_unit (k := k))
    (last_unit (k := k)) p) (value F hf) (value G hg)

end Weighted
end
end FanoThreefolds.PanelF.ConnectedFamilies
