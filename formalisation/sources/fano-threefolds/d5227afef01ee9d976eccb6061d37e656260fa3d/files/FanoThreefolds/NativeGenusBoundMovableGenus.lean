import FanoThreefolds.NativeGenusBoundMovableVanishing
import FanoThreefolds.NativeGenusBoundFirstNeighbourhood
import FanoThreefolds.NativeGenusBoundConormalEuler
import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.BirationalGenus
import StacksFrontier.AlgebraicGeometry.AmpleDegreeCriterion.CurveInputs
import StacksFrontier.AlgebraicGeometry.EulerCharTruncation.Basic

open AlgebraicGeometry CategoryTheory MonoidalCategory

universe u
namespace FanoThreefolds.PanelE.GenusBound.Movable

@[instance_reducible] noncomputable local instance movableGenusTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X C B Y Z : Scheme.{u}}

private theorem euler_nonnegative (p : Y ⟶ Spec (.of k)) [IsProper p]
    (dim : topologicalKrullDim Y ≤ 1) (M : Y.Modules) [M.IsCoherent]
    (v : Subsingleton (cohomologyOverField k p M 1)) :
    0 ≤ eulerCharacteristic k p M := by
  letI := v
  rw [eulerCharacteristic_eq_sub_of_isZero k p M (isZero_cohomologyOverField_two_le k p dim M),
    Module.finrank_zero_of_subsingleton (M := cohomologyOverField k p M 1), Nat.cast_zero, sub_zero]
  omega

private theorem euler_transport {p q : C ⟶ Spec (.of k)} [IsProper p] [IsProper q]
    (eq : p = q) {L T : C.Modules} [L.IsCoherent] [T.IsCoherent] (e : L ≅ T) :
    eulerCharacteristic k p L = eulerCharacteristic k q T := by
  subst q
  exact eulerCharacteristic_eq_of_iso k p e

theorem h1_below (p : X ⟶ Spec (.of k)) [IsProper p] (N : X.Modules)
    [Stacks.Ample.IsInvertibleModule X N] (c : Z ⟶ X) [IsClosedImmersion c]
    (dim : topologicalKrullDim Z ≤ 1)
    (v : Subsingleton (cohomologyOverField k (c ≫ p) ((Scheme.Modules.pullback c).obj N) 1))
    (b : Y ⟶ X) [IsClosedImmersion b] (le : c.ker ≤ b.ker) :
    Subsingleton (cohomologyOverField k (b ≫ p) ((Scheme.Modules.pullback b).obj N) 1) := by
  let a := IsClosedImmersion.lift c b le
  have eq : a ≫ c = b := IsClosedImmersion.lift_fac c b le
  letI : IsClosedImmersion (a ≫ c) := eq.symm ▸ inferInstanceAs (IsClosedImmersion b)
  letI : IsClosedImmersion a := IsClosedImmersion.of_comp_isClosedImmersion a c
  let L := (Scheme.Modules.pullback c).obj N
  letI : Stacks.Ample.IsInvertibleModule Z L := isInvertible_pullbackObj c N
  have cut := h1_closed (c ≫ p) dim a L v
  have result := (cohomologyOverFieldIso k (a ≫ c ≫ p)
    ((Scheme.Modules.pullbackComp a c).app N) 1).toLinearEquiv.toEquiv.subsingleton_congr.mp cut
  change Subsingleton (cohomologyOverField k (a ≫ c ≫ p) ((Scheme.Modules.pullback (a ≫ c)).obj N) 1) at result
  rw [← Category.assoc,eq] at result
  exact result

set_option maxHeartbeats 500000 in
private theorem thickening_nonnegative (p : X ⟶ Spec (.of k)) [IsProper p]
    (N : X.Modules) [Stacks.Ample.IsInvertibleModule X N]
    (c : Z ⟶ X) [IsClosedImmersion c] (dim : topologicalKrullDim Z ≤ 1)
    (v : Subsingleton (cohomologyOverField k (c ≫ p) ((Scheme.Modules.pullback c).obj N) 1))
    (i : C ⟶ X) [IsClosedImmersion i] (d : topologicalKrullDim C = 1)
    (inc : c.ker ≤ i.ker ^ 2)
    [hE : (Stacks.Conormal.conormalSheaf i).IsCoherent]
    [hT : ((Scheme.Modules.pullback i).obj N).IsCoherent]
    [hET : ((Stacks.Conormal.conormalSheaf i : C.Modules) ⊗ (Scheme.Modules.pullback i).obj N : C.Modules).IsCoherent] :
    let E : C.Modules := Stacks.Conormal.conormalSheaf i
    let T := (Scheme.Modules.pullback i).obj N
    0 ≤ eulerCharacteristic k (i ≫ p) (E ⊗ T) + eulerCharacteristic k (i ≫ p) T := by
  intro E T
  obtain ⟨Y,j,b,cj,cb,eq,dy,le,⟨ideal⟩⟩ := first_neighbourhood i
  letI := cj
  letI := cb
  let L := (Scheme.Modules.pullback b).obj N
  let P := (Scheme.Modules.pullback j).obj L
  letI : Stacks.Ample.IsInvertibleModule Y L := isInvertible_pullbackObj b N
  letI : Stacks.Ample.IsInvertibleModule C P := isInvertible_pullbackObj j L
  letI : L.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k (b ≫ p) L
  letI : P.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k (i ≫ p) P
  letI : (E ⊗ P : C.Modules).IsCoherent :=
    AlgebraicGeometry.SheafOfModules.tensorSheaf_isCoherent C.toRingedSpace E P
  have positive := euler_nonnegative (b ≫ p) (dy.trans d).le L (h1_below p N c dim v b (inc.trans le))
  have formula := first_order_euler (b ≫ p) j E ideal L (inferInstanceAs (E ⊗ P : C.Modules).IsCoherent)
  let cmp : P ≅ T := (Scheme.Modules.pullbackComp j b).app N ≪≫ (Scheme.Modules.pullbackCongr eq).app N
  have tri : j ≫ b ≫ p = i ≫ p := by rw [← Category.assoc,eq]
  exact positive.trans_eq (formula.trans (congrArg₂ (· + ·)
    (euler_transport tri (whiskerLeftIso E cmp)) (euler_transport tri cmp)))

variable [IsAlgClosed k]

private theorem genus_le_one [IsIntegral C] (p : C ⟶ Spec (.of k)) [IsProper p]
    (d : topologicalKrullDim C = 1) (T : C.Modules) [Stacks.Ample.IsInvertibleModule C T]
    (zero : invertibleCurveDegree k p d.le T = 0)
    (v : Subsingleton (cohomologyOverField k p T 1)) : genus p ≤ 1 := by
  letI := AlgebraicGeometry.isIso_globalSections_of_isAlgClosed k p
  letI : T.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k p T
  have pos := euler_nonnegative p d.le T v
  rw [eulerCharacteristic_eq_invertibleCurveDegree_add_one_sub_genus k p d.le T,zero] at pos
  omega

private theorem iso_of_positive_genus [IsIntegral C] [IsIntegral B]
    (f : C ⟶ Spec (.of k)) [IsProper f] (d : topologicalKrullDim C = 1)
    (b : B ⟶ C) [IsProper b] (bir : IsBirational b)
    (small : genus f ≤ 1) (pos : genus (b ≫ f) ≠ 0) :
    genus f = 1 ∧ IsIso b := by
  have h := genus_le_and_isIso_of_isProper_of_isBirational k f b bir d.le
  have le := h.1
  have sur : Function.Surjective b.appTop := by
    letI := AlgebraicGeometry.isIso_globalSections_of_isAlgClosed k (b ≫ f)
    have bij := ConcreteCategory.bijective_of_isIso ((Scheme.ΓSpecIso (.of k)).inv ≫ (b ≫ f).appTop)
    rw [Scheme.Hom.comp_appTop] at bij
    intro v
    obtain ⟨a,ha⟩ := bij.2 v
    exact ⟨f.appTop ((Scheme.ΓSpecIso (.of k)).inv a),ha⟩
  exact ⟨by omega, h.2 inferInstance sur (by omega)⟩

set_option maxHeartbeats 900000 in
/-- A smooth proper birational model of a curve in the complete intersection
has genus zero if the intersection contains the doubled curve and its
degree-zero twist has vanishing first cohomology on the intersection. -/
theorem normalization_genus_zero
    (p : X ⟶ Spec (.of k)) [vx : IsProjectiveVariety k p] [Smooth p]
    (dx : topologicalKrullDim X = 3)
    (amp : letI := PanelG.threefoldAnticanonicalInvertible p dx
           Scheme.Modules.IsAmple X (sheafDual (canonicalBundle p)))
    (N : X.Modules) [Stacks.Ample.IsInvertibleModule X N]
    (c : Z ⟶ X) [IsClosedImmersion c] (dim : topologicalKrullDim Z ≤ 1)
    (v : Subsingleton (cohomologyOverField k (c ≫ p) ((Scheme.Modules.pullback c).obj N) 1))
    (i : C ⟶ X) [IsClosedImmersion i] [IsIntegral C] (d : topologicalKrullDim C = 1)
    (inc : c.ker ≤ i.ker ^ 2)
    (zero : invertibleCurveDegree k (i ≫ p) d.le ((Scheme.Modules.pullback i).obj N) = 0)
    [IsIntegral B] (b : B ⟶ C) [IsProper b] (bir : IsBirational b) [Smooth (b ≫ i ≫ p)] :
    genus (b ≫ i ≫ p) = 0 := by
  by_contra nz
  letI : IsProper p := isProper_of_isProjectiveMorphism p vx.isProjective
  letI : IsProper (i ≫ p) := inferInstance
  let T := (Scheme.Modules.pullback i).obj N
  letI : Stacks.Ample.IsInvertibleModule C T := isInvertible_pullbackObj i N
  have sub : i.ker ^ 2 ≤ i.ker := Scheme.IdealSheafData.le_def.mpr fun U => Ideal.pow_le_self (by decide)
  have vt := h1_below p N c dim v i (inc.trans sub)
  have small := genus_le_one (i ≫ p) d T zero vt
  obtain ⟨one,iso⟩ := iso_of_positive_genus (i ≫ p) d b bir small nz
  letI := iso
  letI : Smooth (i ≫ p) :=
    (MorphismProperty.cancel_left_of_respectsIso @Smooth b (i ≫ p)).mp inferInstance
  letI : IsCurve k (i ≫ p) := (isCurve_iff k (i ≫ p)).2 ⟨{
    toIsIntegral := inferInstance
    toIsSeparated := IsProper.toIsSeparated (f := i ≫ p)
    toLocallyOfFiniteType := IsProper.toLocallyOfFiniteType (f := i ≫ p)
    toQuasiCompact := ⟨fun _ _ hU => (i ≫ p).isProperMap.isCompact_preimage hU⟩ },d⟩
  letI : MMP.Mori.IsVariety k p := vx.toIsVariety
  letI : MMP.Mori.IsVariety k (i ≫ p) := (isCurve_iff k (i ≫ p)).mp inferInstance |>.1
  letI : SmoothOfRelativeDimension 3 p := MMP.Intersection.smoothOfRelativeDimension_of_isVariety p 3 dx
  letI : SmoothOfRelativeDimension 1 (i ≫ p) :=
    MMP.Intersection.smoothOfRelativeDimension_of_isVariety (i ≫ p) 1 d
  let E : C.Modules := Stacks.Conormal.conormalSheaf i
  letI : SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} E 2 :=
    Stacks.Conormal.isFiniteLocallyFreeOfRank_conormalSheaf_of_smoothOfRelativeDimension i p 3 1
  letI : E.IsCoherent :=
    Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_of_isFiniteLocallyFreeOfRank k (i ≫ p) E 2
  letI : T.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k (i ≫ p) T
  let A := sheafDual (canonicalBundle p)
  letI : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible p dx
  letI : Stacks.Ample.IsInvertibleModule C ((Scheme.Modules.pullback i).obj A) := isInvertible_pullbackObj i A
  have pos := invertibleCurveDegree_pos_of_isAmple_of_isCurve k (i ≫ p) d.le _
    (isAmple_pullback_of_isFinite i A amp)
  obtain ⟨coh,eq⟩ := conormal_euler p dx i d one T zero
  letI := coh
  have nonneg := thickening_nonnegative p N c dim v i d inc
  letI := AlgebraicGeometry.isIso_globalSections_of_isAlgClosed k (i ≫ p)
  have chi : eulerCharacteristic k (i ≫ p) T = 0 := by
    rw [eulerCharacteristic_eq_invertibleCurveDegree_add_one_sub_genus k (i ≫ p) d.le T]
    change invertibleCurveDegree k (i ≫ p) d.le T = 0 at zero
    rw [zero,one]
    norm_num
  change 0 ≤ eulerCharacteristic k (i ≫ p) (E ⊗ T) + eulerCharacteristic k (i ≫ p) T at nonneg
  change eulerCharacteristic k (i ≫ p) (E ⊗ T) =
    -invertibleCurveDegree k (i ≫ p) d.le ((Scheme.Modules.pullback i).obj A) at eq
  rw [chi,eq,add_zero] at nonneg
  exact (not_le_of_gt pos) (neg_nonneg.mp nonneg)

end FanoThreefolds.PanelE.GenusBound.Movable
