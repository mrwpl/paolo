import DelPezzo.QuadricAffineAxis
import DelPezzo.QuadricMarkedCoordinates
import DelPezzo.QuadricPlaneIncidence
import Mathlib.Tactic.Tauto

open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open DelPezzo.QuadricMarkedCoordinates
open DelPezzo.QuadricPlane (centre lineOrigin)

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace DelPezzo.QuadricRulingBoundary

noncomputable section

variable (k : Type u) [Field k]

private abbrev R := MvPolynomial (Fin 2) k
private abbrev T := Spec (.of (R k))

private def axis (j : Fin 2) : Set (T k) := PrimeSpectrum.zeroLocus {X j}

private def punctured (j j' : Fin 2) : Set (T k) :=
  axis k j ∩ (PrimeSpectrum.basicOpen (X j' : R k) : Set (PrimeSpectrum (R k)))

private def xBefore : Fin 5 → Set (T k) := ![∅, punctured k 0 1, axis k 0, ∅, ∅]
private def yBefore : Fin 5 → Set (T k) := ![punctured k 1 0, ∅, ∅, axis k 1, ∅]
private def xAfter : Fin 5 → Set (T k) := ![∅, axis k 0, axis k 0, ∅, ∅]
private def yAfter : Fin 5 → Set (T k) := ![axis k 1, ∅, ∅, axis k 1, ∅]

private theorem mem_axis (r : T k) (j : Fin 2) : r ∈ axis k j ↔ X j ∈ r.asIdeal :=
  (PrimeSpectrum.mem_zeroLocus _ _).trans Set.singleton_subset_iff

private theorem mem_punctured (r : T k) (j j' : Fin 2) :
    r ∈ punctured k j j' ↔ X j ∈ r.asIdeal ∧ X j' ∉ r.asIdeal :=
  and_congr (mem_axis k r j) (PrimeSpectrum.mem_basicOpen _ _)

private theorem xMap_origin (i : Fin 5) (r : T k) :
    xMap k i r = lineOrigin k ↔ xTuple k i 1 ∈ r.asIdeal :=
  QuadricPlane.point_apply_eq_lineOrigin_iff k _ _ _ r

private theorem yMap_origin (i : Fin 5) (r : T k) :
    yMap k i r = lineOrigin k ↔ yTuple k i 1 ∈ r.asIdeal :=
  QuadricPlane.point_apply_eq_lineOrigin_iff k _ _ _ r

private theorem centre_zero (i : Fin 5) (r : T k) :
    planeMap k i r = centre k 0 ↔
      planeTuple k i 1 ∈ r.asIdeal ∧ planeTuple k i 2 ∈ r.asIdeal := by
  change QuadricCoordinates.point k (planeTuple k i) (planePivot i) _ r = centre k 0 ↔ _
  rw [QuadricPlane.point_apply_eq_centre_iff]
  constructor
  · exact fun h ↦ ⟨h 1 (by decide), h 2 (by decide)⟩
  · rintro ⟨h₁, h₂⟩ j hj
    fin_cases j
    · exact False.elim (hj rfl)
    · exact h₁
    · exact h₂

private theorem centre_one (i : Fin 5) (r : T k) :
    planeMap k i r = centre k 1 ↔
      planeTuple k i 0 ∈ r.asIdeal ∧ planeTuple k i 2 ∈ r.asIdeal := by
  change QuadricCoordinates.point k (planeTuple k i) (planePivot i) _ r = centre k 1 ↔ _
  rw [QuadricPlane.point_apply_eq_centre_iff]
  constructor
  · exact fun h ↦ ⟨h 0 (by decide), h 2 (by decide)⟩
  · rintro ⟨h₀, h₂⟩ j hj
    fin_cases j
    · exact h₀
    · exact False.elim (hj rfl)
    · exact h₂

private theorem punctured_chart_sets (i : Fin 5) :
    {r : T k | xMap k i r = lineOrigin k ∧ yMap k i r ≠ lineOrigin k} = xBefore k i ∧
    {r : T k | yMap k i r = lineOrigin k ∧ xMap k i r ≠ lineOrigin k} = yBefore k i := by
  constructor <;> ext r <;> simp only [Set.mem_setOf_eq, ne_eq, xMap_origin, yMap_origin] <;>
    fin_cases i <;>
    simp [xBefore, yBefore, xTuple, yTuple, mem_axis, mem_punctured,
      r.isPrime.mul_mem_iff_mem_or_mem, r.isPrime.one_notMem] <;> tauto

private theorem plane_chart_fibre_sets (i : Fin 5) :
    planeMap k i ⁻¹' {centre k 0} = xAfter k i ∧
    planeMap k i ⁻¹' {centre k 1} = yAfter k i := by
  constructor <;> ext r <;>
    simp only [Set.mem_preimage, Set.mem_singleton_iff, centre_zero, centre_one] <;>
    fin_cases i <;>
    simp [xAfter, yAfter, planeTuple, mem_axis, r.isPrime.mul_mem_iff_mem_or_mem,
      r.isPrime.one_notMem] <;> tauto

/-- On each affine chart the inverse image of each plane centre is the closure of its
labelled punctured ruling.  This includes all primes of both charts covering the exceptional
curve. -/
theorem labelled_chart_fibres (i : Fin 5) :
    planeMap k i ⁻¹' {centre k 0} =
      closure {r : T k | xMap k i r = lineOrigin k ∧ yMap k i r ≠ lineOrigin k} ∧
    planeMap k i ⁻¹' {centre k 1} =
      closure {r : T k | yMap k i r = lineOrigin k ∧ xMap k i r ≠ lineOrigin k} := by
  obtain ⟨h₁, h₂⟩ := punctured_chart_sets k i
  obtain ⟨h₃, h₄⟩ := plane_chart_fibre_sets k i
  rw [h₁, h₂, h₃, h₄]
  have haxis (j : Fin 2) : closure (axis k j) = axis k j :=
    (PrimeSpectrum.isClosed_zeroLocus _).closure_eq
  have hp (j j' : Fin 2) (h : j ≠ j') : closure (punctured k j j') = axis k j :=
    QuadricAffine.closure_punctured_axis k j j' h
  fin_cases i <;> simp [xAfter, yAfter, xBefore, yBefore, haxis,
    hp 0 1 (by decide), hp 1 0 (by decide)]

private theorem preimage_marked_ruling {Z Q : Scheme.{u}}
    (π : Z ⟶ Q) (f g : Q ⟶ Proj (polyGrading k 1)) (p : Q)
    (hp : ∀ x : Q, x = p ↔ f x = f p ∧ g x = g p)
    (hfx : f p = lineOrigin k) (hgy : g p = lineOrigin k)
    (j : T k ⟶ Z) [IsOpenImmersion j] (x y : T k ⟶ Proj (polyGrading k 1))
    (hx : j ≫ π ≫ f = x) (hy : j ≫ π ≫ g = y) :
    j ⁻¹' quadricRulingTransform π f p =
      closure {r : T k | x r = lineOrigin k ∧ y r ≠ lineOrigin k} := by
  unfold quadricRulingTransform
  rw [j.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage j.continuous]
  congr 1
  ext r
  change (f (π (j r)) = f p ∧ π (j r) ≠ p) ↔ x r = lineOrigin k ∧ y r ≠ lineOrigin k
  have hx' : f (π (j r)) = x r := by
    rw [← Scheme.Hom.comp_apply π f, ← Scheme.Hom.comp_apply, hx]
  have hy' : g (π (j r)) = y r := by
    rw [← Scheme.Hom.comp_apply π g, ← Scheme.Hom.comp_apply, hy]
  rw [ne_eq, hp (π (j r)), hfx, hgy, hx', hy']
  tauto

/-- The two fibre equalities on the entire covered scheme, for the specified morphisms to
the marked quadric and the plane. -/
theorem labelled_fibres_of_chart_tuples {Z Q : Scheme.{u}} (π : Z ⟶ Q)
    (f g : Q ⟶ Proj (polyGrading k 1)) (φ : Z ⟶ Proj (polyGrading k 2)) (p : Q)
    (hp : ∀ q : Q, q = p ↔ f q = f p ∧ g q = g p)
    (hpx : f p = lineOrigin k) (hpy : g p = lineOrigin k)
    (j : Fin 5 → (T k ⟶ Z)) [∀ i, IsOpenImmersion (j i)]
    (hcov : ∀ z : Z, ∃ i, z ∈ Set.range (j i))
    (hx : ∀ i, j i ≫ π ≫ f = xMap k i) (hy : ∀ i, j i ≫ π ≫ g = yMap k i)
    (hφ : ∀ i, j i ≫ φ = planeMap k i) :
    φ ⁻¹' {centre k 0} = quadricRulingTransform π f p ∧
    φ ⁻¹' {centre k 1} = quadricRulingTransform π g p := by
  have hlocal (i : Fin 5) (v : Fin 2) :
      (j i) ⁻¹' (φ ⁻¹' {centre k v}) = planeMap k i ⁻¹' {centre k v} := by
    ext r
    change φ (j i r) = centre k v ↔ planeMap k i r = centre k v
    rw [← Scheme.Hom.comp_apply, hφ]
  have heq {S S' : Set Z} (h : ∀ i, (j i) ⁻¹' S = (j i) ⁻¹' S') : S = S' := by
    ext z
    obtain ⟨i, r, rfl⟩ := hcov z
    exact Set.ext_iff.mp (h i) r
  constructor
  · apply heq
    intro i
    rw [hlocal, preimage_marked_ruling k π f g p hp hpx hpy (j i) _ _ (hx i) (hy i)]
    exact (labelled_chart_fibres k i).1
  · apply heq
    intro i
    have hp' (q : Q) : q = p ↔ g q = g p ∧ f q = f p := (hp q).trans and_comm
    rw [hlocal, preimage_marked_ruling k π g f p hp' hpy hpx (j i) _ _ (hy i) (hx i)]
    exact (labelled_chart_fibres k i).2

end

end DelPezzo.QuadricRulingBoundary
