import FanoThreefolds.NativeGenusBoundMovableGenus
import FanoThreefolds.NativeGenusBoundConfinedCurve
import FanoThreefolds.NativeGenusBoundNormalizeMap
import MMP.AlgebraicGeometry.Curves.NormalizationLiftInvertible
import MMP.AlgebraicGeometry.Morphisms.HProjective

/-! Apply the deformation argument to the actual normalization of an
integral curve in the base of a pencil. -/

open AlgebraicGeometry CategoryTheory MonoidalCategory
open MMP.Mori (degreeOn)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Movable

@[instance_reducible] noncomputable local instance normalizationTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X Y C Z : Scheme.{u}}

private theorem normalized_degree [IsIntegral Y] [IsIntegral C]
    (r : Y ⟶ Spec (.of k)) [IsProper r] [IsCurve k r]
    (i : Y ⟶ X) (b : C ⟶ Y) [IsFinite b] [Surjective b] (bir : IsBirational b)
    [IsCurve k (b ≫ r)] (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H] :
    invertibleCurveDegree k (b ≫ r) (IsCurve.topologicalKrullDim_eq_one (f := b ≫ r)).le
      ((Scheme.Modules.pullback (b ≫ i)).obj H) =
    invertibleCurveDegree k r (IsCurve.topologicalKrullDim_eq_one (f := r)).le
      ((Scheme.Modules.pullback i).obj H) := by
  have nc : ¬ ∃ y : Y, ∀ x : C, b.base x = y := by
    rintro ⟨y,all⟩
    letI : Subsingleton Y := ⟨by
      intro z t
      obtain ⟨w,rfl⟩ := b.surjective z
      obtain ⟨v,rfl⟩ := b.surjective t
      exact (all w).trans (all v).symm⟩
    have zero : topologicalKrullDim Y = 0 := topologicalKrullDim_eq_zero_of_subsingleton
    exact (by decide : (1 : WithBot ℕ∞) ≠ 0)
      ((IsCurve.topologicalKrullDim_eq_one (f := r)).symm.trans zero)
  let L := (Scheme.Modules.pullback i).obj H
  letI : Stacks.Ample.IsInvertibleModule Y L := isInvertible_pullbackObj i H
  letI : IsDominant b := bir.isDominant
  let e : (Scheme.Modules.pullback b).obj L ≅ (Scheme.Modules.pullback (b ≫ i)).obj H :=
    (Scheme.Modules.pullbackComp b i).app H
  have eq := invertibleCurveDegree_pullback_eq_degreeOver_mul k (b ≫ r) r b rfl nc L
  rw [(Point.degree_one_iff_isBirational b).mpr bir,Nat.cast_one,one_mul] at eq
  exact (invertibleCurveDegree_eq_of_iso k (b ≫ r)
    (IsCurve.topologicalKrullDim_eq_one (f := b ≫ r)).le e).symm.trans eq

variable [IsAlgClosed k]

set_option maxHeartbeats 500000 in
private theorem canonical_negative (p : X ⟶ Spec (.of k)) [vx : IsProjectiveVariety k p]
    [Smooth p] [SmoothOfRelativeDimension 3 p] (dx : topologicalKrullDim X = 3)
    (amp : letI := PanelG.threefoldAnticanonicalInvertible p dx
           Scheme.Modules.IsAmple X (sheafDual (canonicalBundle p)))
    (s : C ⟶ Spec (.of k)) [IsCurve k s] [IsProper s] (f : C ⟶ X) [IsFinite f] :
    letI := Stacks.Discriminant.isInvertible_relativeDifferentialForms p 3
    invertibleCurveDegree k s (IsCurve.topologicalKrullDim_eq_one (f := s)).le
      ((Scheme.Modules.pullback f).obj (Scheme.Hom.relativeDifferentialForms p 3)) < 0 := by
  let K := canonicalBundle p
  let A := sheafDual K
  let L := (Scheme.Modules.pullback f).obj A
  let D := (Scheme.Modules.pullback f).obj K
  letI : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible p dx
  letI : Stacks.Ample.IsInvertibleModule X K := Stacks.Discriminant.isInvertible_relativeDifferentialForms p 3
  letI : Stacks.Ample.IsInvertibleModule C L := isInvertible_pullbackObj f A
  letI : Stacks.Ample.IsInvertibleModule C D := isInvertible_pullbackObj f K
  letI : Stacks.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property K :=
    Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ inferInstance
  let ev : A ⊗ K ≅ 𝟙_ X.Modules :=
    @asIso _ _ _ _ (Stacks.SheafOfModules.evaluation X.sheaf.obj X.ringCatSheaf.property K)
      (Stacks.SheafOfModules.Invertible.isIso_evaluation X.sheaf.obj X.ringCatSheaf.property K)
  let prod : L ⊗ D ≅ 𝟙_ C.Modules :=
    (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso f A K).symm ≪≫
      (Scheme.Modules.pullback f).mapIso ev ≪≫ Scheme.Modules.pullbackUnitIso f
  letI : Stacks.SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 L :=
    Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ inferInstance
  letI : Stacks.SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 D :=
    Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ inferInstance
  letI : Stacks.Ample.IsInvertibleModule C (L ⊗ D) :=
    (Stacks.SheafOfModules.isInvertible_tensorSheaf C.presheaf C.ringCatSheaf.2 L D).toAlgebraicGeometry
  have d := (IsCurve.topologicalKrullDim_eq_one (f := s)).le
  have sum : invertibleCurveDegree k s d L + invertibleCurveDegree k s d D = 0 :=
    (invertibleCurveDegree_tensorSheaf_eq_add k s d L D).symm.trans
      (invertibleCurveDegree_eq_zero_of_iso_unit k s d _ prod)
  have pos : 0 < invertibleCurveDegree k s d L :=
    invertibleCurveDegree_pos_of_isAmple_of_isCurve k s d _ (isAmple_pullback_of_isFinite f A amp)
  change invertibleCurveDegree k s d D < 0
  omega

set_option maxHeartbeats 900000 in
/-- A supporting twist of degree zero on a curve cannot have vanishing
first cohomology on a subscheme containing its first neighbourhood if
the pencil is negative there and has no fixed surface. -/
theorem nonnegative_of_neighbourhood [CharZero k]
    (p : X ⟶ Spec (.of k)) [vx : IsProjectiveVariety k p] [Smooth p]
    (dx : topologicalKrullDim X = 3)
    (amp : letI := PanelG.threefoldAnticanonicalInvertible p dx
           Scheme.Modules.IsAmple X (sheafDual (canonicalBundle p)))
    (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H] (u v : Γ(H, ⊤))
    (base : topologicalKrullDim ((zeroScheme X H u ⊔ zeroScheme X H v).support : Set X) ≤ 1)
    (N : X.Modules) [Stacks.Ample.IsInvertibleModule X N]
    (c : Z ⟶ X) [IsClosedImmersion c] (dim : topologicalKrullDim Z ≤ 1)
    (van : Subsingleton (cohomologyOverField k (c ≫ p) ((Scheme.Modules.pullback c).obj N) 1))
    (I : X.IdealSheafData) [IsIntegral I.subscheme] (d : topologicalKrullDim I.subscheme = 1)
    (inc : c.ker ≤ I ^ 2) (zero : degreeOn k p I.subschemeι d.le N = 0) :
    0 ≤ degreeOn k p I.subschemeι d.le H := by
  by_contra! neg
  letI : IsProper p := isProper_of_isProjectiveMorphism p vx.isProjective
  let Y := I.subscheme
  let i : Y ⟶ X := I.subschemeι
  let r := i ≫ p
  letI : IsIntegral Y := inferInstanceAs (IsIntegral I.subscheme)
  letI : IsClosedImmersion i := inferInstanceAs (IsClosedImmersion I.subschemeι)
  letI : IsProper r := inferInstanceAs (IsProper (i ≫ p))
  letI : IsCurve k r := (isCurve_iff k r).2 ⟨{
    toIsIntegral := inferInstance
    toIsSeparated := IsProper.toIsSeparated (f := r)
    toLocallyOfFiniteType := IsProper.toLocallyOfFiniteType (f := r)
    toQuasiCompact := ⟨fun _ _ hU => r.isProperMap.isCompact_preimage hU⟩ },d⟩
  letI : IsVariety k r := ((isCurve_iff k r).mp inferInstance).1
  have py : IsProjectiveVariety k r :=
    (isProjectiveVariety_iff k r).2 ⟨inferInstance,
      (MMP.isProjectiveMorphism_of_isClosedImmersion i).comp vx.isProjective⟩
  let h := MMP.finite_irreducibleComponents_of_isIntegral Y
  let C := Y.normalizationScheme h
  let b : C ⟶ Y := Y.normalization h
  let s := b ≫ r
  have pack := MMP.Threefold.normalization_spec r
  letI : IsNormal C := pack.1.2.1
  letI : IsFinite b := pack.1.2.2.1
  letI : Surjective b := pack.1.2.2.2.1
  letI : IsIntegral C := pack.1.1.toIsIntegral
  letI : IsCurve k s := MMP.Fourfold.isCurve_normalization_comp r h
  letI : Smooth s := MMP.Fourfold.smooth_normalization_comp r h
  letI pc : IsProjectiveVariety k s := pack.2.2.2.2 py
  letI : IsProper s := isProper_of_isProjectiveMorphism s pc.isProjective
  have bir : IsBirational b := Scheme.isBirational_normalization Y h
  have lift : ∀ a : C ⟶ Y, IsDominant a → ∃ σ : C ⟶ C, σ ≫ b = a := by
    intro a dom
    exact (pack.2.2.1 C a).exists
  have gen : genus s = 0 :=
    normalization_genus_zero p dx amp N c dim van i d
      (by change c.ker ≤ I.subschemeι.ker ^ 2; rw [I.ker_subschemeι]; exact inc) zero b bir
  letI : MMP.Mori.IsVariety k p := vx.toIsVariety
  letI : SmoothOfRelativeDimension 3 p :=
    MMP.Intersection.smoothOfRelativeDimension_of_isVariety p 3 dx
  have negK := canonical_negative p dx amp s (b ≫ i)
  have negH := lt_of_eq_of_lt (normalized_degree r i b bir H) neg
  have ds := (IsCurve.topologicalKrullDim_eq_one (f := s)).le
  exact not_confined s p I b bir lift (Category.assoc b i p) gen negK H negH _
    (zeroScheme X H u ⊔ zeroScheme X H v).support.isClosed base
    (fun g _ hg => pencil_confined s ds H u v g hg)

end FanoThreefolds.PanelE.GenusBound.Movable
