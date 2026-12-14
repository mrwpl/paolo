import FanoThreefolds.APIGenusThreeDeformationUnit09
import StacksFrontier.AlgebraicGeometry.PolarizedAlgebraization.ProjFlat
import Mathlib.RingTheory.Flat.TorsionFree

open AlgebraicGeometry CategoryTheory MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
universe u
namespace FanoThreefolds.PanelE.API20261208
open API20261207
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {k : Type u} [Field k]

/-- A common divisor divides the quartic norm, which has degree zero in the cover
coordinate. A constant divisor of the monic cover equation is a unit. -/
private theorem move_relPrime (Q : polyGrading k 4 2) (G : polyGrading k 4 4)
    (a : k) (nz : Q.val^2 - a^2 • G.val ≠ 0) :
    let W := (coverPair Q G).move a
    IsRelPrime W.quadric.val W.quartic.val := by
  intro W c hq hg
  let e := lastPolynomial k 5
  let q := Polynomial.C Q.val
  let g := Polynomial.C G.val
  let A := Polynomial.C (MvPolynomial.C (σ := Fin 5) a)
  have h₁ : e c ∣ q - A * Polynomial.X := by
    have h := map_dvd e hq
    change e c ∣ e (rename Fin.castSucc Q.val - a • X (Fin.last 5)) at h
    have hc : e (MvPolynomial.C a) = A := by
      rw [← MvPolynomial.rename_C (R := k) Fin.castSucc a]
      exact lastPolynomial_base _
    rw [smul_eq_C_mul,map_sub,map_mul,hc] at h
    simpa only [e,lastPolynomial_base,lastPolynomial_X] using h
  have h₂ : e c ∣ Polynomial.X^2 - g := by
    have h := map_dvd e hg
    change e c ∣ e (X (Fin.last 5)^2 - rename Fin.castSucc G.val) at h
    simpa only [e,map_sub,map_pow,lastPolynomial_base,lastPolynomial_X] using h
  have div : e c ∣ Polynomial.C (Q.val ^ 2 - a ^ 2 • G.val) := by
    have h := dvd_add (dvd_mul_of_dvd_left h₁ (q + A * Polynomial.X)) (dvd_mul_of_dvd_left h₂ (A^2))
    convert h using 1
    simp only [smul_eq_C_mul,map_sub,map_mul,map_pow,q,g,A]
    ring
  have le := Polynomial.natDegree_le_of_dvd div (Polynomial.C_ne_zero.mpr nz)
  rw [Polynomial.natDegree_C] at le
  by_contra bad
  have nonunit : ¬IsUnit (e c) := fun h => bad (by simpa using h.map e.symm)
  exact (Nat.not_lt_of_ge le) (Polynomial.natDegree_pos_of_not_isUnit_of_dvd_monic
    (Polynomial.monic_X_pow_sub_C _ (by decide : 2 ≠ 0)) nonunit h₂)

/-- Regularity of `t-a` modulo the pair follows by lifting the single Koszul
syzygy of the specialized equations. -/
private theorem pencil_scalar_regular (W : WeightedPair k) (a : k)
    (rel : IsRelPrime (W.move a).quadric.val (W.move a).quartic.val)
    (ng : (W.move a).quartic.val ≠ 0) :
    IsSMulRegular W.pencil.coordinateRing (Polynomial.X - Polynomial.C a) := by
  let d := W.pencil.quadric.val
  let g := W.pencil.quartic.val
  let r := Polynomial.X - Polynomial.C a
  let ev := MvPolynomial.map (σ := Fin 6) (Polynomial.evalRingHom a)
  have regular : IsRelPrime (ev d) (ev g) := by
    change IsRelPrime (W.pencil.map _).quadric.val (W.pencil.map _).quartic.val
    rwa [W.specialize_pencil]
  have nonzero : ev g ≠ 0 := by
    change (W.pencil.map _).quartic.val ≠ 0
    rwa [W.specialize_pencil]
  have cancel {p : MvPolynomial (Fin 6) (Polynomial k)} : ev p = 0 → C r ∣ p :=
    (C_dvd_iff_map_hom_eq_zero (Polynomial.evalRingHom a) r
      (fun _ => Polynomial.dvd_iff_isRoot.symm) p).mpr
  apply isSMulRegular_iff_right_eq_zero_of_smul.mpr
  intro z hz
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
  have hz' : Ideal.Quotient.mk W.pencil.ideal.toIdeal (C r * p) = 0 := by
    rw [← MvPolynomial.smul_eq_C_mul]
    exact (map_smul (Ideal.Quotient.mkₐ (Polynomial k) W.pencil.ideal.toIdeal) r p).trans hz
  obtain ⟨u,v,eq⟩ := Ideal.mem_span_pair.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz')
  change u*d + v*g = C r*p at eq
  have er : ev (C r) = 0 := by simp [ev,r]
  have van := congrArg ev eq
  simp only [map_add,map_mul,er,zero_mul] at van
  have div : ev g ∣ ev u * ev d := ⟨-ev v,by linear_combination van⟩
  obtain ⟨b,hb⟩ := regular.symm.dvd_of_dvd_mul_right div
  have hv : ev v = -(b * ev d) := by
    apply mul_left_cancel₀ nonzero
    rw [hb] at van
    linear_combination van
  obtain ⟨c,hc⟩ := (MvPolynomial.map_surjective (σ := Fin 6) (Polynomial.evalRingHom a)
    (fun x => ⟨Polynomial.C x,Polynomial.eval_C⟩)) b
  change ev c = b at hc
  obtain ⟨u',hu⟩ := cancel (p := u - c*g) (by rw [map_sub,map_mul,hc,hb]; ring)
  obtain ⟨v',hv'⟩ := cancel (p := v + c*d) (by rw [map_add,map_mul,hc,hv]; ring)
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply Ideal.mem_span_pair.mpr
  refine ⟨u',v',?_⟩
  apply mul_left_cancel₀ (MvPolynomial.C_ne_zero.mpr (Polynomial.X_sub_C_ne_zero a))
  change C r*(u'*d + v'*g) = C r*p
  linear_combination eq - d*hu - g*hv'

/-- Flatness of the weighted projective family over the whole parameter line. -/
theorem cover_pencil_flat [IsAlgClosed k] (Q : polyGrading k 4 2) (G : polyGrading k 4 4)
    (nz : ∀ a : k, Q.val^2 - a^2 • G.val ≠ 0) : Flat (coverPair Q G).pencil.toSpec := by
  let W := coverPair Q G
  have linear (a : k) := pencil_scalar_regular W a (move_relPrime Q G a (nz a)) (by
    intro h
    have coeff := coverEquation_shape G.val |>.1
    change coverEquation G.val = 0 at h
    rw [h] at coeff
    exact zero_ne_one coeff)
  let M := W.pencil.coordinateRing
  letI : Module.IsTorsionFree (Polynomial k) M := by
    constructor
    intro p reg
    have nzp := isRegular_iff_ne_zero.mp reg
    have prod (l : Multiset k) : IsSMulRegular M (l.map (Polynomial.X - Polynomial.C ·)).prod := by
      induction l using Multiset.induction_on with
      | empty =>
        rw [Multiset.map_zero, Multiset.prod_zero]
        exact (isUnit_one (M := Polynomial k)).isSMulRegular M
      | cons a l ih => simpa using (linear a).mul ih
    conv in IsSMulRegular M p => rw [(IsAlgClosed.splits p).eq_prod_roots]
    exact (((isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr nzp)).map Polynomial.C).isSMulRegular M).mul (prod p.roots)
  apply Proj.flat_toSpecZero_comp_algebraMap W.pencil.grading
  intro d
  exact inferInstance

end
end FanoThreefolds.PanelE.API20261208
