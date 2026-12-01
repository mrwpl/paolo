import Negativity.RationalMapToProjectiveLine

/-! Homogeneous coordinate scaling behind the projective chart transition. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

/-- Multiplying every degree-one coordinate by a scalar multiplies evaluation
of a homogeneous polynomial of degree `n` by the `n`-th power of that scalar. -/
theorem homogeneous_eval₂_scale {k R : Type u} [CommRing k] [CommRing R]
    (φ : k →+* R) (g : Fin 2 → R) (b : R)
    {p : MvPolynomial (Fin 2) k} {n : ℕ}
    (hp : p.IsHomogeneous n) :
    MvPolynomial.eval₂Hom φ (fun i => b * g i) p =
      b ^ n * MvPolynomial.eval₂Hom φ g p := by
  classical
  rw [p.as_sum, map_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hdegree : d.degree = n := by
    have hcoeff : p.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    rw [Finsupp.degree_eq_weight_one]
    exact hp hcoeff
  simp only [MvPolynomial.eval₂Hom_monomial]
  rw [← hdegree]
  simp_rw [mul_pow]
  simp only [Finsupp.prod]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [Finsupp.degree_apply]
  ring

/-- The two homogeneous coordinate evaluations are related by the expected
projective scaling on each graded piece. -/
theorem reverseChartCoordinateMap_eq_scaled_on_homogeneous
    {k : Type u} [Field k] (X : Scheme.{u})
    (φ : k →+* Γ(X, ⊤)) (a b : Γ(X, ⊤)) (hab : a * b = 1)
    {p : MvPolynomial (Fin 2) k} {n : ℕ} (hp : p.IsHomogeneous n) :
    reverseChartCoordinateMap X φ b p =
      b ^ n * chartCoordinateMap X φ a p := by
  have hmap : reverseChartCoordinateMap X φ b =
      MvPolynomial.eval₂Hom φ
        (fun i : Fin 2 => b * (if i = 0 then 1 else a)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [reverseChartCoordinateMap]
    · intro i
      fin_cases i <;> simp [reverseChartCoordinateMap, hab, mul_comm]
  rw [hmap]
  exact homogeneous_eval₂_scale φ (fun i : Fin 2 => if i = 0 then 1 else a) b hp

/-- The rational-function chart coordinates are inverse after transfer to
global sections of the overlap subscheme. -/
theorem rationalChartCoordinates_mul_eq_one
    (C : Scheme.{u}) [IsIntegral C] (f : C.functionField) (hf : f ≠ 0) :
    let U := rationalRegularLocus C f
    let V := rationalRegularLocus C f⁻¹
    let W := U ⊓ V
    W.topIso.inv
        (C.presheaf.map (homOfLE (inf_le_left : W ≤ U)).op
          (rationalRegularSection C f)) *
      W.topIso.inv
        (C.presheaf.map (homOfLE (inf_le_right : W ≤ V)).op
          (rationalRegularSection C f⁻¹)) = 1 := by
  let U := rationalRegularLocus C f
  let V := rationalRegularLocus C f⁻¹
  let W := U ⊓ V
  have h := rationalRegularSection_mul_inv_on_overlap C f hf
  exact (map_mul W.topIso.inv.hom _ _).symm.trans
    ((congrArg W.topIso.inv h).trans (map_one W.topIso.inv.hom))

/-- On the actual overlap, the two projective coordinate evaluations differ
by a degree-dependent power of the unit representing `f⁻¹`. -/
theorem rationalChartCoordinateMaps_scaled
    {k : Type u} [Field k] {C : Scheme.{u}} [IsIntegral C]
    (sC : C ⟶ Spec (.of k)) (f : C.functionField) (hf : f ≠ 0)
    {p : MvPolynomial (Fin 2) k} {n : ℕ} (hp : p.IsHomogeneous n) :
    let U := rationalRegularLocus C f
    let V := rationalRegularLocus C f⁻¹
    let W := U ⊓ V
    let a := W.topIso.inv
      (C.presheaf.map (homOfLE (inf_le_left : W ≤ U)).op
        (rationalRegularSection C f))
    let b := W.topIso.inv
      (C.presheaf.map (homOfLE (inf_le_right : W ≤ V)).op
        (rationalRegularSection C f⁻¹))
    reverseChartCoordinateMap W.toScheme (baseRingHomOnOpen sC W) b p =
      b ^ n * chartCoordinateMap W.toScheme (baseRingHomOnOpen sC W) a p := by
  let U := rationalRegularLocus C f
  let V := rationalRegularLocus C f⁻¹
  let W := U ⊓ V
  let a := W.topIso.inv
    (C.presheaf.map (homOfLE (inf_le_left : W ≤ U)).op
      (rationalRegularSection C f))
  let b := W.topIso.inv
    (C.presheaf.map (homOfLE (inf_le_right : W ≤ V)).op
      (rationalRegularSection C f⁻¹))
  exact reverseChartCoordinateMap_eq_scaled_on_homogeneous W.toScheme
    (baseRingHomOnOpen sC W) a b (rationalChartCoordinates_mul_eq_one C f hf) hp


end Negativity
