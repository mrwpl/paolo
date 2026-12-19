import FanoThreefolds.NativeGenusBoundContractedDegree
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierPullbackCorollaries
import StacksFrontier.AlgebraicGeometry.Variety.Curve.DivisorDegreeTwist
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! Intersection of a contracted curve with a divisor embedded by the contraction. -/

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.Divisors (IsEffectiveCartierDivisor IsPullbackDefined divisorSheaf)
open MMP.Mori (degreeOn)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Point

attribute [local instance] recognitionDivisorInvertible

variable {k : Type u} [Field k] {X Y C T : Scheme.{u}}

private theorem closed_subpoint_rank (p : T ⟶ Spec (.of k)) [IsClosedImmersion p] :
    letI : Algebra k Γ(T, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop).hom.toAlgebra
    Module.finrank k Γ(T, ⊤) ≤ 1 := by
  letI : Algebra k Γ(T, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop).hom.toAlgebra
  have onto : Function.Surjective (Algebra.linearMap k Γ(T, ⊤)) := by
    have app : Function.Surjective p.appTop := p.app_surjective ⊤ (isAffineOpen_top _)
    exact app.comp (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv).2
  exact (LinearMap.finrank_le_finrank_of_surjective onto).trans (Module.finrank_self k).le

private theorem proper_cut [IsIntegral C]
    (E : X.IdealSheafData) [eff : IsEffectiveCartierDivisor E]
    (j : X ⟶ Y) [IsClosedImmersion (E.subschemeι ≫ j)]
    (i : C ⟶ X) [IsClosedImmersion i] (d : topologicalKrullDim C = 1)
    (y : Y) (pt : Set.range (i ≫ j) = {y}) : IsPullbackDefined i E := by
  apply Stacks.Divisors.isPullbackDefined_of_isReduced i E eff
  intro ξ hξ hit
  rw [genericPoints_eq_singleton, Set.mem_singleton_iff] at hξ
  subst ξ
  have all (x : C) : i x ∈ E.support :=
    (genericPoint_specializes x).mem_closed (E.support.isClosed.preimage i.continuous) hit
  have val (x : C) : j (i x) = y := by
    have mem : (i ≫ j) x ∈ Set.range (i ≫ j) := ⟨x,rfl⟩
    rw [pt,Set.mem_singleton_iff] at mem
    exact mem
  let a (x : C) : E.subscheme := ⟨i x,all x⟩
  letI : Subsingleton C := by
    constructor
    intro x z
    have eq : a x = a z :=
      (E.subschemeι ≫ j).isClosedEmbedding.injective ((val x).trans (val z).symm)
    exact i.isClosedEmbedding.injective (congrArg (fun u : E.subscheme => E.subschemeι u) eq)
  have dz : topologicalKrullDim C = 0 := topologicalKrullDim_eq_zero_of_subsingleton
  exact (by decide : (1 : WithBot ℕ∞) ≠ 0) (d.symm.trans dz)

private theorem embeds_cut (E : X.IdealSheafData) (j : X ⟶ Y)
    [IsClosedImmersion (E.subschemeι ≫ j)] (i : C ⟶ X) [IsClosedImmersion i] :
    IsClosedImmersion ((E.comap i).subschemeι ≫ i ≫ j) := by
  let D := E.comap i
  have inc : E ≤ D.map i := Scheme.IdealSheafData.le_map_iff_comap_le.mpr le_rfl
  let a := D.subschemeMap E i inc
  have sq : a ≫ E.subschemeι = D.subschemeι ≫ i := D.subschemeMap_subschemeι E i inc
  letI : IsClosedImmersion (a ≫ E.subschemeι) := by rw [sq]; infer_instance
  letI : IsClosedImmersion a := IsClosedImmersion.of_comp_isClosedImmersion a E.subschemeι
  change IsClosedImmersion (D.subschemeι ≫ i ≫ j)
  rw [← Category.assoc,← sq,Category.assoc]
  infer_instance

private theorem intersection_subpoint [IsAlgClosed k] [IsIntegral C]
    (q : X ⟶ Spec (.of k)) [IsProper q] (r : Y ⟶ Spec (.of k)) [IsProper r]
    (j : X ⟶ Y) (tr : j ≫ r = q) (i : C ⟶ X) [IsClosedImmersion i]
    (y : Y) (cl : IsClosed ({y} : Set Y)) (pt : Set.range (i ≫ j) = {y})
    (E : X.IdealSheafData) [IsClosedImmersion (E.subschemeι ≫ j)] :
    IsClosedImmersion ((E.comap i).subschemeι ≫ i ≫ q) := by
  let D := E.comap i
  let p := pointOfClosedPoint r y cl
  have hp : p ≫ r = 𝟙 _ := pointOfClosedPoint_comp r y cl
  letI : IsClosedImmersion p := isClosedImmersion_of_comp_eq_id r p hp
  have triangle : (i ≫ j) ≫ r = i ≫ q := by rw [Category.assoc,tr]
  letI : LocallyOfFiniteType ((i ≫ j) ≫ r) := by
    rw [triangle]
    exact IsProper.toLocallyOfFiniteType (f := i ≫ q)
  have constant : i ≫ j = (i ≫ q) ≫ p := by
    apply ext_of_apply_eq r Set.univ isOpen_univ.isLocallyClosed dense_univ
    · intro x _ _
      have mem : (i ≫ j) x ∈ Set.range (i ≫ j) := ⟨x,rfl⟩
      rw [pt,Set.mem_singleton_iff] at mem
      exact mem.trans (pointOfClosedPoint_apply r y cl ((i ≫ q) x)).symm
    · rw [triangle,Category.assoc,hp,Category.comp_id]
  letI : IsClosedImmersion ((D.subschemeι ≫ i ≫ q) ≫ p) := by
    rw [Category.assoc,← constant]
    exact embeds_cut E j i
  exact IsClosedImmersion.of_comp_isClosedImmersion (D.subschemeι ≫ i ≫ q) p

/-- The scheme intersection embeds in the reduced rational point which
is the image of the curve. Positive intersection therefore forces length one. -/
theorem contracted_intersection_one [IsAlgClosed k] [IsIntegral C]
    (q : X ⟶ Spec (.of k)) [IsProper q] (r : Y ⟶ Spec (.of k)) [IsProper r]
    (j : X ⟶ Y) (tr : j ≫ r = q) (i : C ⟶ X) [IsClosedImmersion i]
    (d : topologicalKrullDim C = 1) (y : Y) (cl : IsClosed ({y} : Set Y))
    (pt : Set.range (i ≫ j) = {y})
    (E : X.IdealSheafData) [IsEffectiveCartierDivisor E] [IsClosedImmersion (E.subschemeι ≫ j)]
    (pos : 0 < degreeOn k q i d.le (divisorSheaf E)) :
    degreeOn k q i d.le (divisorSheaf E) = 1 := by
  let D := E.comap i
  letI pull : IsPullbackDefined i E := proper_cut E j i d y pt
  letI : IsEffectiveCartierDivisor D := pull
  letI : IsClosedImmersion (D.subschemeι ≫ i ≫ q) := intersection_subpoint q r j tr i y cl pt E
  letI : Algebra k Γ(D.subscheme, ⊤) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (D.subschemeι ≫ i ≫ q).appTop).hom.toAlgebra
  let e : (Scheme.Modules.pullback i).obj (divisorSheaf E) ≅ divisorSheaf D :=
    Stacks.Divisors.invertibleSheafPullbackIso i E
  have eq : degreeOn k q i d.le (divisorSheaf E) = (Module.finrank k Γ(D.subscheme, ⊤) : ℤ) :=
    (invertibleCurveDegree_eq_of_iso k (i ≫ q) d.le e).trans
      (invertibleCurveDegree_invertibleSheaf_eq_finrank_globalSections k (i ≫ q) d.le D)
  have bound : Module.finrank k Γ(D.subscheme, ⊤) ≤ 1 := closed_subpoint_rank (D.subschemeι ≫ i ≫ q)
  omega

end FanoThreefolds.PanelE.GenusBound.Point
