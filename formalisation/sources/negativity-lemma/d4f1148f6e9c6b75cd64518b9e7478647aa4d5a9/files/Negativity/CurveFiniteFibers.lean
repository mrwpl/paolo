import Negativity.PrincipalCurveDegree
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.Topology.KrullDimension

/-! Dimension-one finiteness for closed subsets, toward finiteness of a
nonconstant morphism of proper integral curves. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Order

namespace Negativity

universe u

attribute [local instance] specializationPreorder

/-- Every proper closed subset of a Noetherian integral curve is finite. -/
theorem finite_closed_subset_of_krullDim_one
    (C : Scheme.{u}) [IsIntegral C] [IsNoetherian C]
    (hC : Order.krullDim C = 1)
    (s : Set C) (hs : IsClosed s) (hne : s ≠ Set.univ) :
    s.Finite := by
  letI : QuasiSober s := hs.isClosedEmbedding_subtypeVal.quasiSober
  have hclosure : closure s ≠ Set.univ := by simpa [hs.closure_eq] using hne
  have hfinite : {x ∈ s | coheight x = 1}.Finite :=
    NoetherianSpace.finite_coheight_one_of_closure_ne_univ hclosure
  apply hfinite.subset
  intro x hx
  refine ⟨hx, ?_⟩
  have hlt : x < genericPoint C :=
    QuasiSober.val_lt_genericPoint_of_closure_ne_univ hclosure ⟨x, hx⟩
  have hpos : 0 < coheight x := by
    apply coheight_pos.mpr
    intro hmax
    exact hlt.2 (hmax hlt.1)
  have hle : coheight x ≤ 1 := by
    simpa [hC] using (coheight_le_krullDim x)
  exact le_antisymm hle (Order.one_le_iff_ne_zero.mpr (ne_of_gt hpos))

/-- On an integral one-dimensional scheme every point other than the
generic point is closed. -/
theorem isClosed_singleton_of_ne_genericPoint
    (P : Scheme.{u}) [IsIntegral P]
    (hP : Order.krullDim P = 1)
    (x : P) (hx : x ≠ genericPoint P) :
    IsClosed ({x} : Set P) := by
  letI : PartialOrder P := specializationOrder P
  have hdim : Order.krullDim P ≤ 1 := hP.le
  obtain hmin | hmax := (Order.krullDim_le_one_iff).mp hdim x
  · have hclosure : closure ({x} : Set P) = {x} := by
      rw [closure_singleton_eq_Iic]
      ext y
      simp only [Set.mem_Iic, Set.mem_singleton_iff]
      exact ⟨fun hy => le_antisymm hy (hmin hy), fun hy => hy ▸ le_rfl⟩
    exact closure_eq_iff_isClosed.mp hclosure
  · exfalso
    have hle : x ≤ genericPoint P := genericPoint_specializes x
    exact hx (le_antisymm hle (hmax hle))

/-- The generic point of an integral curve is not a closed point. -/
theorem not_isClosed_genericPoint_of_krullDim_one
    (P : Scheme.{u}) [IsIntegral P]
    (hP : Order.krullDim P = 1) :
    ¬ IsClosed ({genericPoint P} : Set P) := by
  intro hclosed
  letI : PartialOrder P := specializationOrder P
  obtain ⟨x, y, hxy⟩ := (Order.one_le_krullDim_iff).mp (by rw [hP])
  have hall : ({genericPoint P} : Set P) = Set.univ := by
    calc
      _ = closure ({genericPoint P} : Set P) := hclosed.closure_eq.symm
      _ = Set.univ := genericPoint_closure P
  have hx : x = genericPoint P := by
    apply Set.mem_singleton_iff.mp
    rw [hall]
    exact Set.mem_univ x
  have hy : y = genericPoint P := by
    apply Set.mem_singleton_iff.mp
    rw [hall]
    exact Set.mem_univ y
  exact (hxy.ne (hx.trans hy.symm))

/-- A proper morphism from a Noetherian integral curve is finite once its
generic fiber is finite and every other target point is closed. This isolates
the geometric part of the finite-map-to-projective-line route. -/
theorem isFinite_of_finite_generic_fiber
    {C P : Scheme.{u}} [IsIntegral C] [IsNoetherian C]
    (hC : Order.krullDim C = 1) (f : C ⟶ P) [IsProper f]
    (hgeneric : (f ⁻¹' {f.base (genericPoint C)}).Finite)
    (hclosed : ∀ y : P, y ≠ f.base (genericPoint C) → IsClosed ({y} : Set P)) :
    IsFinite f := by
  have hfib : ∀ y : P, (f ⁻¹' {y}).Finite := by
    intro y
    by_cases hy : y = f.base (genericPoint C)
    · simpa [hy] using hgeneric
    · have hs : IsClosed (f ⁻¹' {y}) :=
        (hclosed y hy).preimage f.continuous
      have hne : f ⁻¹' {y} ≠ (Set.univ : Set C) := by
        intro heq
        have hm : genericPoint C ∈ f ⁻¹' {y} := heq ▸ Set.mem_univ _
        exact hy hm.symm
      exact finite_closed_subset_of_krullDim_one C hC _ hs hne
  letI : LocallyQuasiFinite f :=
    LocallyQuasiFinite.of_finite_preimage_singleton f hfib
  exact IsFinite.of_isProper_of_locallyQuasiFinite f

/-- For proper integral one-dimensional schemes, finiteness of a dominant
morphism reduces to finiteness of its generic fiber. -/
theorem isFinite_of_finite_generic_fiber_between_curves
    {C P : Scheme.{u}} [IsIntegral C] [IsNoetherian C] [IsIntegral P]
    (hC : Order.krullDim C = 1) (hP : Order.krullDim P = 1)
    (f : C ⟶ P) [IsProper f]
    (hmap : f.base (genericPoint C) = genericPoint P)
    (hgeneric : (f ⁻¹' {genericPoint P}).Finite) :
    IsFinite f := by
  apply isFinite_of_finite_generic_fiber hC f
  · simpa only [hmap] using hgeneric
  · intro y hy
    exact isClosed_singleton_of_ne_genericPoint P hP y
      (by simpa only [hmap] using hy)

/-- The generic fiber of a dominant proper map of integral curves consists
only of the source's generic point. Properness sends each closed source point
to a closed target point. -/
theorem finite_generic_fiber_of_dominant_proper_curves
    {C P : Scheme.{u}} [IsIntegral C] [IsIntegral P]
    (hC : Order.krullDim C = 1) (hP : Order.krullDim P = 1)
    (f : C ⟶ P) [IsProper f]
    (_hmap : f.base (genericPoint C) = genericPoint P) :
    (f ⁻¹' {genericPoint P}).Finite := by
  apply (Set.finite_singleton (genericPoint C)).subset
  intro x hx
  by_contra hne
  have hclosedx := isClosed_singleton_of_ne_genericPoint C hC x hne
  have hclosedimage : IsClosed ({f.base x} : Set P) := by
    simpa only [Set.image_singleton] using f.isClosedMap {x} hclosedx
  have hfx : f.base x = genericPoint P := hx
  rw [hfx] at hclosedimage
  exact (not_isClosed_genericPoint_of_krullDim_one P hP) hclosedimage

/-- A dominant proper morphism of integral Noetherian curves is finite. -/
theorem isFinite_of_dominant_proper_curves
    {C P : Scheme.{u}} [IsIntegral C] [IsNoetherian C] [IsIntegral P]
    (hC : Order.krullDim C = 1) (hP : Order.krullDim P = 1)
    (f : C ⟶ P) [IsProper f]
    (hmap : f.base (genericPoint C) = genericPoint P) :
    IsFinite f := by
  exact isFinite_of_finite_generic_fiber_between_curves hC hP f hmap
    (finite_generic_fiber_of_dominant_proper_curves hC hP f hmap)

end Negativity
