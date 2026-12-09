import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open MvPolynomial

namespace FanoThreefolds.DegreeOnePreparation.WeightedSextic

noncomputable section

variable {k A : Type*} [Field k] [CharZero k] [CommRing A] [Algebra k A]

/-- Complete the square in weight three and translate the weight-two coordinate.
Both new coordinates are explicitly invertible changes over the ternary coefficient
algebra. The leading cubic coefficient is any nonzero scalar. -/
theorem exists_short_equation_coordinates (φ : MvPolynomial (Fin 3) k →ₐ[k] A)
    (x y : A) (a : k) (ha : a ≠ 0) (l b v c d : MvPolynomial (Fin 3) k)
    (hl : l.IsHomogeneous 1) (hb : b.IsHomogeneous 2) (hv : v.IsHomogeneous 3)
    (hc : c.IsHomogeneous 4) (hd : d.IsHomogeneous 6)
    (h : y ^ 2 = algebraMap k A a * x ^ 3 + φ b * x ^ 2 + φ c * x + φ d +
        (φ l * x + φ v) * y) :
    ∃ (p q f g : MvPolynomial (Fin 3) k) (x' y' : A),
      p.IsHomogeneous 2 ∧ q.IsHomogeneous 3 ∧ f.IsHomogeneous 4 ∧ g.IsHomogeneous 6 ∧
      x' = algebraMap k A a * x + φ p ∧
      y' = algebraMap k A a * (y - (algebraMap k A (1/2 : k) * φ l * x + φ q)) ∧
      y' ^ 2 = x' ^ 3 + φ f * x' + φ g ∧
      algebraMap k A a⁻¹ * (x' - φ p) = x ∧
      algebraMap k A a⁻¹ * y' + (algebraMap k A (1/2 : k) * φ l * x + φ q) = y := by
  let h₂ := (1/2 : k)
  let h₃ := (1/3 : k)
  let B := b + C h₂ ^ 2 * l ^ 2
  let E := c + C h₂ * l * v
  let F := d + C h₂ ^ 2 * v ^ 2
  let p := C h₃ * B
  let q := C h₂ * v
  let f := C a * E - C h₃ * B ^ 2
  let g := C a ^ 2 * F - C a * p * E + C (2 : k) * p ^ 3
  let x' := algebraMap k A a * x + φ p
  let y' := algebraMap k A a * (y - (algebraMap k A h₂ * φ l * x + φ q))
  have const (t : k) := isHomogeneous_C (Fin 3) t
  have bH : B.IsHomogeneous 2 := hb.add (((const h₂).pow 2).mul (hl.pow 2))
  have eH : E.IsHomogeneous 4 := hc.add ((((const h₂).mul hl).mul hv))
  have fH : F.IsHomogeneous 6 := hd.add (((const h₂).pow 2).mul (hv.pow 2))
  have pH : p.IsHomogeneous 2 := (const h₃).mul bH
  refine ⟨p,q,f,g,x',y',pH,(const h₂).mul hv,
    ((const a).mul eH).sub ((const h₃).mul (bH.pow 2)),
    ((((const a).pow 2).mul fH).sub (((const a).mul pH).mul eH)).add ((const 2).mul (pH.pow 3)),
    rfl,rfl,?_,?_,?_⟩
  · have two : (2 : A) * algebraMap k A h₂ = 1 := by
      calc (2 : A) * algebraMap k A h₂ = algebraMap k A ((2 : k) * h₂) := by rw [map_mul,map_ofNat]
           _ = 1 := by rw [show (2 : k) * h₂ = 1 by norm_num [h₂], map_one]
    have three : (3 : A) * algebraMap k A h₃ = 1 := by
      calc (3 : A) * algebraMap k A h₃ = algebraMap k A ((3 : k) * h₃) := by rw [map_mul,map_ofNat]
           _ = 1 := by rw [show (3 : k) * h₃ = 1 by norm_num [h₃], map_one]
    have completeSquare : (y - (algebraMap k A h₂ * φ l * x + φ q)) ^ 2 =
        algebraMap k A a * x^3 + φ B * x^2 + φ E * x + φ F := by
      dsimp only [q,B,E,F]
      simp only [map_add,map_mul,map_pow,MvPolynomial.C_eq_algebraMap,AlgHom.commutes]
      linear_combination h + (algebraMap k A h₂ * φ l * φ v * x -
        (φ l * x + φ v) * y) * two
    dsimp only [y',x']
    rw [mul_pow,completeSquare]
    dsimp only [p,f,g]
    simp only [map_add,map_mul,map_pow,map_sub,MvPolynomial.C_eq_algebraMap,AlgHom.commutes,map_ofNat]
    linear_combination -(algebraMap k A a ^ 2 * φ B * x ^ 2 +
      algebraMap k A h₃ * algebraMap k A a * φ B ^ 2 * x +
      algebraMap k A h₃ ^ 2 * φ B ^ 3) * three
  · change algebraMap k A a⁻¹ * (algebraMap k A a * x + φ p - φ p) = x
    rw [add_sub_cancel_right, ← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]
  · change algebraMap k A a⁻¹ * (algebraMap k A a * _) + _ = y
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul, sub_add_cancel]

end

end FanoThreefolds.DegreeOnePreparation.WeightedSextic
