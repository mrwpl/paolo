import FanoThreefolds.NativeGenusBoundCurveMarks
import MMP.AlgebraicGeometry.Intersection.CurveDegreeProjection
import MMP.AlgebraicGeometry.Intersection.Nef
import StacksFrontier.AlgebraicGeometry.AmpleDegreeCriterion.CurveInputs
import StacksFrontier.AlgebraicGeometry.Properties.ReducedClosedSubscheme
import Mathlib.Data.Set.Finite.Lemmas

/-! A pencil whose base has dimension at most one has only finitely many
negative integral curves. Minimize the ratio of its degree to the degree
of any fixed ample invertible sheaf on that finite set. -/

open AlgebraicGeometry CategoryTheory TopologicalSpace
open MMP.Mori (degreeOn IsNef)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Movable

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X C : Scheme.{u}}

private theorem curve_of_integral [IsIntegral C] (s : C ⟶ Spec (.of k))
    [IsProper s] (d : topologicalKrullDim C = 1) : IsCurve k s :=
  (isCurve_iff k s).2 ⟨{
    toIsIntegral := inferInstance
    toIsSeparated := IsProper.toIsSeparated (f := s)
    toLocallyOfFiniteType := IsProper.toLocallyOfFiniteType (f := s)
    toQuasiCompact := ⟨fun _ _ hU => s.isProperMap.isCompact_preimage hU⟩ },d⟩

/-- Testing the ideals of integral curves suffices for nefness with
respect to every closed immersion of an integral proper curve. -/
theorem nef_of_ideals (p : X ⟶ Spec (.of k)) [IsProper p] (L : X.Modules)
    [Stacks.Ample.IsInvertibleModule X L]
    (nonneg : ∀ (I : X.IdealSheafData) (_ : IsIntegral I.subscheme)
      (d : topologicalKrullDim I.subscheme = 1), 0 ≤ degreeOn k p I.subschemeι d.le L) :
    IsNef k p L := by
  intro C i emb ic pc d
  letI : IsCurve k (i ≫ p) := curve_of_integral _ d
  by_cases pt : ∃ x : X, Set.range i = {x}
  · exact (MMP.Mori.degreeOn_eq_zero_of_range_eq_singleton p i L pt).ge
  have curve := MMP.Mori.isCurve_imageι_comp p i pt
  have h := nonneg i.ker (MMP.Mori.isIntegral_image i) curve.topologicalKrullDim_eq_one
  have formula := MMP.Mori.degreeOn_eq_degreeOver_mul p i L pt
  exact (mul_nonneg (Int.natCast_nonneg _) h).trans formula.ge

theorem ample_degree_positive (p : X ⟶ Spec (.of k)) [IsProper p] (A : X.Modules)
    [Stacks.Ample.IsInvertibleModule X A] (amp : Scheme.Modules.IsAmple X A)
    (I : X.IdealSheafData) (hI : IsIntegral I.subscheme)
    (d : topologicalKrullDim I.subscheme = 1) :
    0 < degreeOn k p I.subschemeι d.le A := by
  letI : IsCurve k (I.subschemeι ≫ p) := curve_of_integral _ d
  exact invertibleCurveDegree_pos_of_isAmple_of_isCurve k (I.subschemeι ≫ p) d.le _
    (isAmple_pullback_of_isFinite I.subschemeι A amp)

variable (p : X ⟶ Spec (.of k)) [IsProper p] (H : X.Modules)
  [Stacks.Ample.IsInvertibleModule X H]

def negativeCurves : Set X.IdealSheafData :=
  {I | IsIntegral I.subscheme ∧ ∃ d : topologicalKrullDim I.subscheme = 1,
    degreeOn k p I.subschemeι d.le H < 0}

theorem negative_in_base (u v : Γ(H, ⊤)) {I : X.IdealSheafData}
    (neg : I ∈ negativeCurves p H) :
    I.support ≤ (zeroScheme X H u ⊔ zeroScheme X H v).support := by
  obtain ⟨hI,d,lt⟩ := neg
  rw [Scheme.IdealSheafData.support_sup]
  intro x hx
  exact ⟨negative_in_zero (I.subschemeι ≫ p) d.le I.subschemeι H lt u ⟨x,hx⟩,
    negative_in_zero (I.subschemeι ≫ p) d.le I.subschemeι H lt v ⟨x,hx⟩⟩

/-- This finiteness is for the reduced embedded curves, so changing a
parametrization cannot create new members of the finite set. -/
theorem finite_negative_curves (u v : Γ(H, ⊤))
    (dim : topologicalKrullDim ((zeroScheme X H u ⊔ zeroScheme X H v).support : Set X) ≤ 1) :
    (negativeCurves p H).Finite := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  letI : IsNoetherian X := ⟨⟩
  letI : NoetherianSpace X := AlgebraicGeometry.IsNoetherian.noetherianSpace (X := X)
  let B := zeroScheme X H u ⊔ zeroScheme X H v
  obtain ⟨S,fin,cl,irr,cov⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible B.support.isClosed
  refine Set.Finite.of_injOn (f := fun I : X.IdealSheafData => (I.support : Set X)) ?_ ?_ fin
  · intro I hi
    have sub := negative_in_base p H u v hi
    obtain ⟨hI,d,-⟩ := hi
    have ip : IsIrreducible (I.support : Set X) := by
      rw [← I.range_subschemeι]
      simpa only [Set.image_univ] using
        (IrreducibleSpace.isIrreducible_univ I.subscheme).image I.subschemeι I.subschemeι.continuous.continuousOn
    have hit : ip.genericPoint ∈ (B.support : Set X) :=
      sub (ip.isGenericPoint_genericPoint I.support.isClosed).mem
    rw [cov] at hit
    obtain ⟨Z,hZ,hx⟩ := Set.mem_sUnion.mp hit
    have inc : (I.support : Set X) ⊆ Z := by
      rw [← ip.closure_genericPoint I.support.isClosed]
      exact closure_minimal (Set.singleton_subset_iff.mpr hx) (cl Z hZ)
    have inside : Z ⊆ (B.support : Set X) := by rw [cov]; exact Set.subset_sUnion_of_mem hZ
    have eq := curve_equal I.support.isClosed ((topologicalKrullDim_support_eq I).trans d)
      (irr Z hZ) ((topologicalKrullDim_le_of_subset inside).trans dim) inc
    change (I.support : Set X) ∈ S
    rw [eq]
    exact hZ
  · intro I hi J hj eq
    letI : IsIntegral I.subscheme := hi.1
    letI : IsIntegral J.subscheme := hj.1
    have same : I.support = J.support := SetLike.coe_injective eq
    exact (I.eq_vanishingIdeal_of_isReduced_subscheme J.support same).trans
      (J.eq_vanishingIdeal_of_isReduced_subscheme J.support rfl).symm

private theorem minimum_ratio {T : Type*} [Finite T] [Nonempty T]
    (a b : T → ℤ) (pos : ∀ t, 0 < b t) :
    ∃ t, ∀ w, a t * b w ≤ a w * b t := by
  obtain ⟨t,_,le⟩ := Set.exists_min_image Set.univ (fun w => (a w : ℚ) / b w)
    (Set.finite_univ) Set.univ_nonempty
  refine ⟨t,fun w => ?_⟩
  have h := (div_le_div_iff₀ (show 0 < (b t : ℚ) by exact_mod_cast pos t)
    (show 0 < (b w : ℚ) by exact_mod_cast pos w)).mp (le w (Set.mem_univ w))
  exact_mod_cast h

/-- The minimum is attained and its supporting class has nonnegative
degree on every integral curve of the original variety. -/
theorem negative_minimum (u v : Γ(H, ⊤))
    (dim : topologicalKrullDim ((zeroScheme X H u ⊔ zeroScheme X H v).support : Set X) ≤ 1)
    (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A] (amp : Scheme.Modules.IsAmple X A)
    (bad : ¬ IsNef k p H) :
    ∃ (I : X.IdealSheafData) (_ : IsIntegral I.subscheme) (d : topologicalKrullDim I.subscheme = 1),
      degreeOn k p I.subschemeι d.le H < 0 ∧
      ∀ (J : X.IdealSheafData) (_ : IsIntegral J.subscheme) (e : topologicalKrullDim J.subscheme = 1),
        degreeOn k p I.subschemeι d.le H * degreeOn k p J.subschemeι e.le A ≤
        degreeOn k p J.subschemeι e.le H * degreeOn k p I.subschemeι d.le A := by
  let T := negativeCurves p H
  have nonempty : T.Nonempty := by
    by_contra empty
    apply bad
    refine nef_of_ideals p H fun I ic d => le_of_not_gt fun h => ?_
    exact empty ⟨I,ic,d,h⟩
  letI : Nonempty T := nonempty.to_subtype
  letI : Finite T := (finite_negative_curves p H u v dim).to_subtype
  have dc (w : T) : topologicalKrullDim w.val.subscheme = 1 := w.property.2.choose
  let a (w : T) := degreeOn k p w.val.subschemeι (dc w).le H
  let b (w : T) := degreeOn k p w.val.subschemeι (dc w).le A
  have pos (w : T) : 0 < b w := ample_degree_positive p A amp _ w.property.1 (dc w)
  obtain ⟨t,le⟩ := minimum_ratio a b pos
  have neg : a t < 0 := t.property.2.choose_spec
  refine ⟨t.val,t.property.1,dc t,neg,?_⟩
  intro J intJ e
  rcases lt_or_ge (degreeOn k p J.subschemeι e.le H) 0 with h|h
  · exact le ⟨J,intJ,e,h⟩
  · exact (mul_nonpos_of_nonpos_of_nonneg neg.le (ample_degree_positive p A amp J intJ e).le).trans
      (mul_nonneg h (pos t).le)

end FanoThreefolds.PanelE.GenusBound.Movable
