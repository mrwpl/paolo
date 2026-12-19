import FanoThreefolds.NativeGenusBoundPolarForms
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

open MvPolynomial
open scoped Pointwise
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Projection
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

variable {R : Type u} [CommRing R]

theorem span_product_range {ι : Type*} (u : R) (b : ι → R) :
    Ideal.span (Set.range (fun i => u * b i)) =
      Ideal.span {u} * Ideal.span (Set.range b) := by
  rw [Ideal.span_mul_span,Set.singleton_mul]
  apply congrArg Ideal.span
  ext t
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨b i,Set.mem_range_self i,rfl⟩
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨i,rfl⟩

theorem divide_principal [IsDomain R] {ι : Type*} (d : ι → R) (u : R) (nz : u ≠ 0)
    (gen : Ideal.span (Set.range d) = Ideal.span {u}) :
    ∃ b : ι → R, (∀ i, d i = u * b i) ∧ Ideal.span (Set.range b) = ⊤ := by
  have dvd (i) : ∃ t, d i = u * t :=
    Ideal.mem_span_singleton.mp (gen.le (Ideal.subset_span (Set.mem_range_self i)))
  choose b hb using dvd
  refine ⟨b,hb,(Ideal.span_singleton_mul_right_inj nz).mp ?_⟩
  rw [Ideal.mul_top,← span_product_range,← funext hb,gen]

/-- This works also at points outside the original normalization chart:
one of the coordinates of y is one, while c itself may be zero. -/
private theorem polar_division (c u z w l q : R)
    (unit : c * z + u * w = 1) (relation : c * l + u * q = 0) :
    u * (w * l - z * q) = l ∧ c * (w * l - z * q) = -q := by
  constructor
  · calc
      _ = (c*z+u*w)*l - z*(c*l+u*q) := by ring
      _ = l := by rw [unit,relation]; ring
  · calc
      _ = w*(c*l+u*q) - (c*z+u*w)*q := by ring
      _ = -q := by rw [unit,relation]; ring

variable {k : Type u} [Field k] [Algebra k R] {n : ℕ} {J : Type}
    (a : Fin (n+1)) (x : Fin (n+1) → k) (F : J → polyGrading k n 2)
    (avoid : ∀ (K : Type u) [Field K] [Algebra k K] (b : Fin (n+1) → K),
      b a = 0 → (∀ i, aeval b (F i).val = 0) →
      (∀ i, directional (fun t => algebraMap k K (x t)) b (F i).val = 0) → b = 0)

include avoid in
private theorem divided_generate (b : Fin (n+1) → R) (ba : b a = 0)
    (gen : Ideal.span (Set.range b) = ⊤)
    (h : J → R) (c u : R)
    (decomp : ∀ i, u * h i = aeval b (polarForm x (F i)).val ∧
      c * h i = -aeval b (F i).val) :
    Ideal.span (Set.range h) = ⊤ := by
  by_contra not_top
  obtain ⟨q,hq,inc⟩ := Ideal.exists_le_maximal _ not_top
  letI : q.IsMaximal := hq
  let K := q.ResidueField
  let φ := IsScalarTower.toAlgHom k R K
  let y (i) := φ (b i)
  have van (i) : φ (h i) = 0 :=
    Ideal.algebraMap_residueField_eq_zero.mpr (inc (Ideal.subset_span (Set.mem_range_self i)))
  have polar (i) : aeval y (polarForm x (F i)).val = 0 := by
    refine (comp_aeval_apply b φ _).symm.trans ?_
    rw [← (decomp i).1,map_mul,van,mul_zero]
  have quad (i) : aeval y (F i).val = 0 := by
    refine (comp_aeval_apply b φ _).symm.trans ?_
    have eq : aeval b (F i).val = -(c * h i) := by rw [(decomp i).2,neg_neg]
    rw [eq,map_neg,map_mul,van,mul_zero,neg_zero]
  have tangent (i) : directional (fun t => algebraMap k K (x t)) y (F i).val = 0 :=
    (polar_direction x (F i) y).symm.trans (polar i)
  have zero := avoid K y ((congrArg φ ba).trans (map_zero _)) quad tangent
  have le : Ideal.span (Set.range b) ≤ q := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Ideal.algebraMap_residueField_eq_zero.mp (show φ (b i) = 0 from congrFun zero i)
  exact hq.ne_top (top_unique (gen.ge.trans le))

include avoid in
/-- On every affine chart where the point ideal becomes principal, the
ideal of the actual polar forms is exactly its square. This includes
the exceptional divisor and all points outside the pivot chart. -/
theorem polar_span_square [IsDomain R] (xa : x a = 1) (hit : ∀ i, aeval x (F i).val = 0)
    (y : Fin (n+1) → R) (z : Fin (n+1)) (yz : y z = 1)
    (onX : ∀ i, aeval y (F i).val = 0) (u : R) (nz : u ≠ 0)
    (gen : Ideal.span (Set.range (fun i => y i - y a * algebraMap k R (x i))) =
      Ideal.span {u}) :
    Ideal.span (Set.range (fun i => aeval y (polarForm x (F i)).val)) =
      (Ideal.span {u})^2 := by
  obtain ⟨b,hb,full⟩ := divide_principal _ u nz gen
  have dec (i) : y i = y a * algebraMap k R (x i) + u * b i :=
    (sub_eq_iff_eq_add.mp (hb i)).trans (add_comm _ _)
  have ba : b a = 0 := by
    apply mul_left_cancel₀ nz
    rw [mul_zero,← hb a,xa,map_one,mul_one,sub_self]
  have unit : y a * algebraMap k R (x z) + u * b z = 1 := (dec z).symm.trans yz
  let h (i : J) := b z * aeval b (polarForm x (F i)).val - algebraMap k R (x z) * aeval b (F i).val
  have rel (i) := divided_polar x (F i) (hit i) y b (y a) u nz dec (onX i)
  have both (i) : u * h i = aeval b (polarForm x (F i)).val ∧
      y a * h i = -aeval b (F i).val :=
    polar_division _ _ _ _ _ _ unit (rel i).2
  have free := divided_generate a x F avoid b ba full h (y a) u both
  have eq (i) : aeval y (polarForm x (F i)).val = u^2 * h i := by
    rw [(rel i).1,← (both i).1,sq,mul_assoc]
  rw [funext eq,span_product_range,free,Ideal.mul_top,Ideal.span_singleton_pow]

end
end FanoThreefolds.PanelE.GenusBound.Projection
