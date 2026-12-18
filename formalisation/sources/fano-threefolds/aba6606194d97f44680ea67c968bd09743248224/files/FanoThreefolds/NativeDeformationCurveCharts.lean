import StacksFrontier.AlgebraicGeometry.Algebraization.CurveThroughPoints
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

open AlgebraicGeometry CategoryTheory Topology
universe u
namespace FanoThreefolds.PanelF.Claude20261208

/-- The prime of the generic point in an affine chart has quotient ring of
dimension at most the dimension of the original closed curve. -/
theorem dimension_of_chart_prime {A : Type u} [CommRing A] {B : Scheme.{u}}
    (j : Spec (.of A) ⟶ B) [IsOpenImmersion j] (p : PrimeSpectrum A)
    (C : Set B) (hp : IsGenericPoint (j p) C) :
    ringKrullDim (A ⧸ p.asIdeal) ≤ topologicalKrullDim C := by
  let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk p.asIdeal))
  haveI : IsClosedImmersion q :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have hmem (w : Spec (.of (A ⧸ p.asIdeal))) : (q ≫ j) w ∈ C := by
    apply hp.specializes_iff_mem.mp
    rw [Scheme.Hom.comp_apply]
    apply Specializes.map _ j.continuous
    apply (PrimeSpectrum.le_iff_specializes _ _).1
    intro a ha
    change Ideal.Quotient.mk p.asIdeal a ∈ w.asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
    exact w.asIdeal.zero_mem
  have hi : IsInducing (q ≫ j : _ ⟶ B) :=
    j.isOpenEmbedding.isInducing.comp q.isClosedEmbedding.isInducing
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  exact (hi.codRestrict hmem).topologicalKrullDim_le

/-- A rational point in an affine chart gives the literal quotient map to
the original field, using the given over-field triangle. -/
theorem affine_point_surjective {A k : Type u} [CommRing A] [Field k]
    (b : Spec (.of A) ⟶ Spec (.of k)) (y : Spec (.of k) ⟶ Spec (.of A))
    (hy : y ≫ b = 𝟙 _) : Function.Surjective (Spec.preimage y).hom := by
  have eqn : Spec.preimage b ≫ Spec.preimage y = 𝟙 _ := by
    apply Spec.map_injective
    simpa only [Spec.map_comp, Spec.map_preimage, Spec.map_id] using hy
  intro a
  refine ⟨(Spec.preimage b).hom a, ?_⟩
  exact congrArg (fun f : CommRingCat.of k ⟶ CommRingCat.of k => f.hom a) eqn

theorem affine_point_asIdeal {A k : Type u} [CommRing A] [Field k]
    (y : Spec (.of k) ⟶ Spec (.of A)) :
    (y (IsLocalRing.closedPoint k)).asIdeal = RingHom.ker (Spec.preimage y).hom := by
  have hy : IsLocalRing.closedPoint k = (⟨⊥, inferInstance⟩ : PrimeSpectrum k) :=
    Subsingleton.elim _ _
  rw [hy]
  conv_lhs => rw [← Spec.map_preimage y]
  rfl

/-- Two original-field points of an irreducible closed curve can be joined
through a third original-field point, so each successive pair shares a chart. -/
theorem compare_through_curve_charts {k : Type u} [Field k] [IsAlgClosed k] {B : Scheme.{u}}
    (b : B ⟶ Spec (.of k)) [LocallyOfFiniteType b]
    (C : TopologicalSpace.IrreducibleCloseds B)
    (R : (Spec (.of k) ⟶ B) → (Spec (.of k) ⟶ B) → Prop)
    (trans : ∀ x y z, R x y → R y z → R x z)
    (chart : ∀ (U : B.Opens), IsAffineOpen U → ∀ x y : Spec (.of k) ⟶ B,
      x ≫ b = 𝟙 _ → y ≫ b = 𝟙 _ →
      x (IsLocalRing.closedPoint k) ∈ (C : Set B) → y (IsLocalRing.closedPoint k) ∈ (C : Set B) →
      x (IsLocalRing.closedPoint k) ∈ U → y (IsLocalRing.closedPoint k) ∈ U → R x y)
    (x y : Spec (.of k) ⟶ B) (hx : x ≫ b = 𝟙 _) (hy : y ≫ b = 𝟙 _)
    (hxC : x (IsLocalRing.closedPoint k) ∈ (C : Set B))
    (hyC : y (IsLocalRing.closedPoint k) ∈ (C : Set B)) : R x y := by
  classical
  let _ : JacobsonSpace B := LocallyOfFiniteType.jacobsonSpace b
  obtain ⟨η, hη⟩ := QuasiSober.sober C.isIrreducible' C.isClosed'
  obtain ⟨U, hU, hxU, _⟩ := exists_isAffineOpen_mem_and_subset
    (x := x (IsLocalRing.closedPoint k)) (U := ⊤) (by trivial)
  obtain ⟨V, hV, hyV, _⟩ := exists_isAffineOpen_mem_and_subset
    (x := y (IsLocalRing.closedPoint k)) (U := ⊤) (by trivial)
  obtain ⟨r, ⟨⟨hrC, hrU⟩, hrV⟩, hrc⟩ :=
    nonempty_inter_closedPoints (Z := (C : Set B) ∩ (U : Set B) ∩ (V : Set B))
      ⟨η, ⟨hη.mem, (hη.specializes hxC).mem_open U.isOpen hxU⟩,
        (hη.specializes hyC).mem_open V.isOpen hyV⟩
      ((C.isClosed'.isLocallyClosed.inter U.isOpen.isLocallyClosed).inter V.isOpen.isLocallyClosed)
  have hclosed : IsClosed ({r} : Set B) := mem_closedPoints_iff.mp hrc
  let z := pointOfClosedPoint b r hclosed
  have hz : z ≫ b = 𝟙 _ := pointOfClosedPoint_comp b r hclosed
  have hzr : z (IsLocalRing.closedPoint k) = r := pointOfClosedPoint_apply _ _ _ _
  have hzU : z (IsLocalRing.closedPoint k) ∈ U := by
    rw [hzr]
    exact hrU
  have hzV : z (IsLocalRing.closedPoint k) ∈ V := by
    rw [hzr]
    exact hrV
  apply trans x z y
  · exact chart U hU x z hx hz hxC (by simpa only [hzr] using hrC) hxU hzU
  · exact chart V hV z y hz hy (by simpa only [hzr] using hrC) hyC hzV hyV

end FanoThreefolds.PanelF.Claude20261208
