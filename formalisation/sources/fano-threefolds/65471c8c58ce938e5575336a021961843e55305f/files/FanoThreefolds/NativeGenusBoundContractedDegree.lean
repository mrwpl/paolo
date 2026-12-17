import FanoThreefolds.PanelEPointResiduals
import FanoThreefolds.PanelECanonicalSeparation
import StacksFrontier.AlgebraicGeometry.Blowup.IsomorphismOffCenter.Basic

open AlgebraicGeometry CategoryTheory MonoidalCategory TopologicalSpace
open MMP.Mori (degreeOn)
open Stacks.Divisors (divisorSheaf)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Point

attribute [local instance] recognitionDivisorInvertible
@[instance_reducible] noncomputable local instance contractedTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {Y C : Scheme.{u}}

/-- A nonconstant integral curve which is embedded over an open it meets
has the degree of its actual scheme image, without a covering factor. -/
theorem degree_image_eq (s : Y ⟶ Spec (.of k)) [IsProper s] [IsIntegral C]
    (φ : C ⟶ Y) [IsProper (φ ≫ s)] (d : topologicalKrullDim C = 1)
    (nc : ¬ ∃ y : Y, Set.range φ = {y}) (U : Y.Opens)
    (emb : IsClosedImmersion (φ ∣_ U)) (meet : ∃ c : C, φ c ∈ U)
    (H : Y.Modules) [Stacks.Ample.IsInvertibleModule Y H] (amp : Scheme.Modules.IsAmple Y H) :
    letI : IsProper φ := IsProper.of_comp φ s
    letI : IsProper (φ.imageι ≫ s) := isProper_imageι_comp φ s
    IsIntegral φ.image ∧ IsFinite φ.toImage ∧ 0 < degreeOn k s φ d.le H ∧
      ∃ d' : topologicalKrullDim φ.image = 1, degreeOn k s φ.imageι d'.le H =
        degreeOn k s φ d.le H := by
  letI : IsCurve k (φ ≫ s) := (isCurve_iff k (φ ≫ s)).2 ⟨{
    toIsIntegral := inferInstance
    toIsSeparated := IsProper.toIsSeparated (f := φ ≫ s)
    toLocallyOfFiniteType := IsProper.toLocallyOfFiniteType (f := φ ≫ s)
    toQuasiCompact := ⟨fun _ _ hU => (φ ≫ s).isProperMap.isCompact_preimage hU⟩ },d⟩
  letI : IsProper φ := IsProper.of_comp φ s
  letI : IsCurve k (φ.imageι ≫ s) := MMP.Mori.isCurve_imageι_comp s φ nc
  letI : IsProper (φ.imageι ≫ s) := isProper_imageι_comp φ s
  letI : IsFinite φ.toImage := isFinite_of_not_constant k (φ ≫ s) (φ.imageι ≫ s) φ.toImage
    (by rw [← Category.assoc,φ.toImage_imageι]) (MMP.Mori.not_exists_toImage_eq φ nc)
  letI : IsFinite φ := φ.toImage_imageι ▸ (inferInstance : IsFinite (φ.toImage ≫ φ.imageι))
  have pos : 0 < degreeOn k s φ d.le H := invertibleCurveDegree_pos_of_isAmple_of_isCurve k
    (φ ≫ s) d.le _ (isAmple_pullback_of_isFinite φ H amp)
  refine ⟨inferInstance,inferInstance,pos,IsCurve.topologicalKrullDim_eq_one (f := φ.imageι ≫ s),?_⟩
  have one : degreeOver φ.toImage = 1 := degreeOne_toImage_of_closed_on_open φ U emb meet
  have proj := MMP.Mori.degreeOn_eq_degreeOver_mul s φ H nc
  rw [one,Nat.cast_one,one_mul] at proj
  exact proj.symm

private theorem centre_of_positive (s : Y ⟶ Spec (.of k)) (I : Y.IdealSheafData)
    (i : C ⟶ blowUp I) [IsProper (i ≫ blowUpToBase I ≫ s)] (d : topologicalKrullDim C ≤ 1) :
    let E := exceptionalIdeal I
    letI := Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal I
    letI := Stacks.Divisors.isInvertible_divisorSheaf E
    0 < degreeOn k (blowUpToBase I ≫ s) i d (divisorSheaf E) →
      ∃ c : C, (i ≫ blowUpToBase I) c ∈ I.support := by
  intro E pos
  letI : Stacks.Divisors.IsEffectiveCartierDivisor E :=
    Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal I
  letI := Stacks.Divisors.isInvertible_divisorSheaf E
  by_contra! outside
  have empty : E.comap i = ⊤ := by
    apply (Scheme.IdealSheafData.support_eq_bot_iff _).mp
    rw [Scheme.IdealSheafData.support_comap]
    apply Closeds.ext
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro c
    change i c ∉ (I.comap (blowUpToBase I)).support
    rw [Scheme.IdealSheafData.support_comap]
    exact outside c
  letI : Stacks.Divisors.IsPullbackDefined i E := by
    change Stacks.Divisors.IsEffectiveCartierDivisor (E.comap i)
    rw [empty]
    exact Stacks.Divisors.isEffectiveCartierDivisor_top
  let e : (Scheme.Modules.pullback i).obj (divisorSheaf E) ≅ SheafOfModules.unit C.ringCatSheaf :=
    Stacks.Divisors.invertibleSheafPullbackIso i E ≪≫
      eqToIso (congrArg divisorSheaf empty) ≪≫ Stacks.Divisors.invertibleSheafTopIsoUnit
  exact pos.ne' (invertibleCurveDegree_eq_zero_of_iso_unit k (i ≫ blowUpToBase I ≫ s) d _ e)

set_option maxHeartbeats 500000 in
/-- Blow down an actual curve of degree zero for the double-point system.
Its integral image contains the centre and has polarized degree twice the
strictly positive exceptional intersection number. -/
theorem contracted_image_degree [IsLocallyNoetherian Y] (s : Y ⟶ Spec (.of k)) [IsProper s]
    (I : Y.IdealSheafData) (point : ∃ y : Y, (I.support : Set Y) = {y})
    (H : Y.Modules) [Stacks.Ample.IsInvertibleModule Y H] (amp : Scheme.Modules.IsAmple Y H)
    (A : (blowUp I).Modules) [Stacks.Ample.IsInvertibleModule (blowUp I) A]
    (e : A ⊗ divisorSheaf ((exceptionalIdeal I)^2) ≅ (Scheme.Modules.pullback (blowUpToBase I)).obj H)
    [IsIntegral C] (i : C ⟶ blowUp I) [IsClosedImmersion i]
    [IsProper (i ≫ blowUpToBase I ≫ s)] (d : topologicalKrullDim C = 1)
    (zero : degreeOn k (blowUpToBase I ≫ s) i d.le A = 0) :
    let f := blowUpToBase I
    let E := exceptionalIdeal I
    letI := Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal I
    letI := Stacks.Divisors.isInvertible_divisorSheaf E
    let φ := i ≫ f
    letI : IsProper (φ.imageι ≫ s) := inferInstance
    let m := degreeOn k (f ≫ s) i d.le (divisorSheaf E)
    IsIntegral φ.image ∧ IsFinite φ.toImage ∧ (∃ c : C, φ c ∈ I.support) ∧
      0 < m ∧ ∃ d' : topologicalKrullDim φ.image = 1, degreeOn k s φ.imageι d'.le H = 2 * m := by
  intro f E φ m
  letI : Stacks.Divisors.IsEffectiveCartierDivisor E :=
    Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal I
  letI := Stacks.Divisors.isInvertible_divisorSheaf E
  letI : IsProper (φ.imageι ≫ s) := inferInstance
  let q := f ≫ s
  let D := divisorSheaf E
  let D₂ := divisorSheaf (E^2)
  let B := (Scheme.Modules.pullback f).obj H
  letI : Stacks.Divisors.IsEffectiveCartierDivisor (E^2) :=
    Stacks.Divisors.isEffectiveCartierDivisor_pow inferInstance 2
  letI : Stacks.Ample.IsInvertibleModule (blowUp I) D₂ := Stacks.Divisors.isInvertible_divisorSheaf (E^2)
  letI : Stacks.Ample.IsInvertibleModule (blowUp I) B := isInvertible_pullbackObj f H
  letI : IsProper (φ ≫ s) := by dsimp only [φ]; rw [Category.assoc]; infer_instance
  have nc : ¬ ∃ y : Y, Set.range φ = {y} :=
    fun pt => (residual_double_degree_on_contracted s I H A e i d pt).ne zero.symm
  let U : Y.Opens := ⟨I.supportᶜ,I.support.isClosed.isOpen_compl⟩
  letI : IsIso (f ∣_ U) := isIso_blowUp_restrict_compl_support I
  have emb : IsClosedImmersion (φ ∣_ U) := by
    dsimp only [φ]
    rw [morphismRestrict_comp]
    infer_instance
  have meet : ∃ c : C, φ c ∈ U := by
    obtain ⟨y,hy⟩ := point
    by_contra! outside
    apply nc
    refine ⟨y,Set.range_eq_singleton fun c => ?_⟩
    have hc : φ c ∈ (I.support : Set Y) := by
      by_contra h
      exact outside c h
    rwa [hy,Set.mem_singleton_iff] at hc
  obtain ⟨int,fin,pos,d',eq⟩ := degree_image_eq s φ d nc U emb meet H amp
  let sq : D ⊗ D ≅ D₂ := Stacks.Divisors.invertibleSheafSumIso E E ≪≫
    eqToIso (congrArg divisorSheaf (pow_two E).symm)
  have twice := residual_degree_tensor_add q i d.le D D D₂ sq
  have rel := residual_degree_tensor_add q i d.le A D₂ B e
  have pull : degreeOn k q i d.le B = degreeOn k s φ d.le H :=
    MMP.Mori.degreeOn_pullback_eq_degreeOn_comp q s f i rfl d.le H
  change degreeOn k q i d.le A = 0 at zero
  rw [zero,zero_add,pull] at rel
  have deg : degreeOn k s φ d.le H = 2 * m := rel.symm.trans (twice.symm.trans (two_mul m).symm)
  have positive : 0 < m := by rw [deg] at pos; omega
  exact ⟨int,fin,centre_of_positive s I i d.le positive,positive,d',eq.trans deg⟩

end FanoThreefolds.PanelE.GenusBound.Point
