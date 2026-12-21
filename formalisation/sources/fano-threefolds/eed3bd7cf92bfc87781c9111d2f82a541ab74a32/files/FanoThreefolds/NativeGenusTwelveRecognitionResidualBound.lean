import FanoThreefolds.NativeGenusTwelveRecognitionQuadraticGrowth
import FanoThreefolds.NativeGenusTwelveRecognitionCubicPair
import FanoThreefolds.NativeGenusTwelveRecognitionSkewLift

/-! A common divisor of the four cubic jets is a linear form.
After division, the space left beyond the products of triple sections
has rank at most two, and equality forces a net of multiples. -/

open Module MvPolynomial
open scoped Pointwise
universe u v
namespace FanoThreefolds.PanelE.GenusTwelveRecognition
variable {k : Type u} [Field k] {W : Submodule k (PlaneRing k)}

structure Factor (W : Submodule k (PlaneRing k)) where
  h : PlaneRing k
  B : Submodule k (PlaneRing k)
  h1 : h ∈ Forms k 1
  ne : h ≠ 0
  quad : B ≤ Forms k 2
  rank : finrank k B = 4
  image : B.map (LinearMap.mulLeft k h) = W

namespace Factor

private theorem top_product {σ : Type*} {p q : MvPolynomial σ k} {m n : ℕ}
    (mp : p.totalDegree = m) (nq : q.totalDegree = n) :
    homogeneousComponent (m+n) (p*q) = homogeneousComponent m p * homogeneousComponent n q := by
  calc
    _ = homogeneousComponent (m+n)
        ((∑ i ∈ Finset.range (m+1), homogeneousComponent i p) *
          ∑ j ∈ Finset.range (n+1), homogeneousComponent j q) := by
      simp only [← mp,← nq,sum_homogeneousComponent]
    _ = _ := by
      rw [Finset.sum_mul,map_sum,Finset.sum_eq_single m]
      · rw [Finset.mul_sum,map_sum,Finset.sum_eq_single n]
        · exact homogeneousComponent_eq_self
            ((homogeneousComponent_isHomogeneous _ _).mul (homogeneousComponent_isHomogeneous _ _))
        · intro j hj ne
          rw [Finset.mem_range] at hj
          rw [homogeneousComponent_of_mem
            (forms_mul_generic m j p q),if_neg (by omega)]
        · simp
      · intro i hi ne
        rw [Finset.mem_range] at hi
        rw [Finset.mul_sum,map_sum]
        apply Finset.sum_eq_zero
        intro j hj
        rw [Finset.mem_range] at hj
        rw [homogeneousComponent_of_mem (forms_mul_generic i j p q),if_neg (by omega)]
      · simp
where
  forms_mul_generic (i j : ℕ) (u v : MvPolynomial σ k) :
      homogeneousComponent i u * homogeneousComponent j v ∈ homogeneousSubmodule σ k (i+j) :=
    (homogeneousComponent_isHomogeneous _ _).mul (homogeneousComponent_isHomogeneous _ _)

private theorem image_rank {U : Submodule k (PlaneRing k)} [FiniteDimensional k U]
    {a : PlaneRing k} (ne : a ≠ 0) :
    finrank k (U.map (LinearMap.mulLeft k a)) = finrank k U := by
  have r := rank_split U (LinearMap.mulLeft k a)
  have mono : Function.Injective (LinearMap.mulLeft k a) :=
    fun _ _ e => mul_left_cancel₀ ne e
  rw [LinearMap.ker_eq_bot.mpr mono,inf_bot_eq,finrank_bot,add_zero] at r
  exact r

theorem of_not_mobile (le : W ≤ Forms k 3) (rank : finrank k W = 4)
    (miss : ¬ CubicPair.Mobile W) : Nonempty (Factor W) := by
  unfold CubicPair.Mobile at miss
  push Not at miss
  obtain ⟨p,hp,all⟩ := miss
  have positive : 0 < p.totalDegree := by
    by_contra! h
    have d := Nat.eq_zero_of_le_zero h
    have e := totalDegree_eq_zero_iff_eq_C.mp d
    have n : p.coeff 0 ≠ 0 := fun z => hp.ne_zero (e.trans (by rw [z,map_zero]))
    exact hp.not_unit (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mpr
      ⟨isUnit_iff_ne_zero.mpr n,d⟩)
  let a := homogeneousComponent p.totalDegree p
  let G := LinearMap.mulLeft k a
  have fac : W ≤ (Forms k (3-p.totalDegree)).map G := by
    intro w hw
    by_cases z : w = 0
    · rw [z]
      exact Submodule.zero_mem _
    obtain ⟨q,hq⟩ := all w hw
    have nq : q ≠ 0 := right_ne_zero_of_mul (hq ▸ z : p*q ≠ 0)
    have h : p.totalDegree + q.totalDegree = 3 :=
      (totalDegree_mul_of_isDomain hp.ne_zero nq).symm.trans
        (hq ▸ IsHomogeneous.totalDegree (le hw) z : (p*q).totalDegree = 3)
    refine ⟨homogeneousComponent (3-p.totalDegree) q,homogeneousComponent_mem _ _,?_⟩
    change homogeneousComponent _ p * homogeneousComponent _ q = w
    rw [show 3-p.totalDegree = q.totalDegree by omega,← top_product (p := p) (q := q) rfl rfl,h,← hq]
    exact homogeneousComponent_eq_self (le hw)
  have d : p.totalDegree = 1 := by
    have bound := rank.ge.trans ((Submodule.finrank_mono fac).trans (Submodule.finrank_map_le _ _))
    by_contra neq
    have m : 3-p.totalDegree = 0 ∨ 3-p.totalDegree = 1 := by omega
    rcases m with e|e <;> rw [e,Forms,finrank_homogeneousSubmodule,Fintype.card_fin] at bound <;>
      revert bound <;> decide
  rw [d,show 3-1 = 2 by decide] at fac
  have ne : a ≠ 0 := by
    intro e
    have zero : W = ⊥ := by
      apply eq_bot_iff.mpr
      intro x hx
      obtain ⟨v,hv,rfl⟩ := fac hx
      apply (Submodule.mem_bot k).mpr
      change a*v = 0
      rw [e,zero_mul]
    rw [zero,finrank_bot] at rank
    contradiction
  let B := Forms k 2 ⊓ W.comap G
  letI : FiniteDimensional k B := Submodule.finiteDimensional_of_le
    (show B ≤ Forms k 2 from inf_le_left)
  have same : B.map G = W := by
    apply le_antisymm
    · rintro _ ⟨b,hb,rfl⟩
      exact hb.2
    · intro w hw
      obtain ⟨v,hv,rfl⟩ := fac hw
      exact ⟨v,⟨hv,hw⟩,rfl⟩
  have ha : a ∈ Forms k 1 := by
    unfold a
    rw [d]
    exact homogeneousComponent_mem _ _
  have rankB : finrank k B = 4 :=
    (image_rank (U := B) ne).symm.trans
      ((congrArg (fun U : Submodule k (PlaneRing k) => finrank k U) same).trans rank)
  exact ⟨⟨a,B,ha,ne,inf_le_left,rankB,same⟩⟩

variable (d : Factor W)

theorem member {x : PlaneRing k} (hx : x ∈ d.B) : d.h*x ∈ W :=
  d.image.le ⟨_,hx,rfl⟩

theorem divide {x : PlaneRing k} (hx : x ∈ W) : ∃ t ∈ d.B, x = d.h*t := by
  obtain ⟨t,ht,eq⟩ := d.image.ge hx
  exact ⟨_,ht,eq.symm⟩

theorem lower : finrank k (Forms k 2 * d.B : Submodule k (PlaneRing k)) ≤
    finrank k (Forms k 2 * W : Submodule k (PlaneRing k)) := by
  letI : FiniteDimensional k d.B := Submodule.finiteDimensional_of_le d.quad
  letI := finite_product (V := Forms k 2) (U := d.B)
  have le : W ≤ Forms k 3 := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := d.divide hx
    exact forms_mul d.h1 (d.quad ht)
  letI : FiniteDimensional k W := Submodule.finiteDimensional_of_le le
  letI := finite_product (V := Forms k 2) (U := W)
  rw [← image_rank (U := Forms k 2 * d.B) d.ne]
  apply Submodule.finrank_mono
  rw [Submodule.map_le_iff_le_comap]
  apply Submodule.mul_le.mpr
  intro x hx b hb
  change d.h*(x*b) ∈ Forms k 2 * W
  rw [mul_left_comm]
  exact Submodule.mul_mem_mul hx (d.member hb)

end Factor

variable {R : Type v} [CommRing R] [Algebra k R]
  {ρ : R →ₐ[k] k} {V : Submodule k R}

noncomputable abbrev squareSpace (V : Submodule k R) (ρ : R →ₐ[k] k) :=
  (orderSpace V ρ 3 * orderSpace V ρ 3 : Submodule k R)

noncomputable abbrev residualSpace (V : Submodule k R) (ρ : R →ₐ[k] k) :=
  (orderSpace (V*V) ρ 6).map (squareSpace V ρ).mkQ

namespace Frame
variable [CharZero k] [IsAlgClosed k] [IsDomain R]
    (f : Frame ρ) (o : Orders V ρ)

include f o in
theorem residual_count :
    finrank k (Forms k 2 * f.leading V 3 : Submodule k (PlaneRing k)) +
      finrank k (residualSpace V ρ) ≤ 15 := by
  letI := o.finite
  letI := finite_product (V := V) (U := V)
  letI := finite_orderSpace (V*V) ρ 5
  letI := finite_orderSpace (V*V) ρ 6
  letI : FiniteDimensional k (f.leading (V*V) 5) :=
    Submodule.finiteDimensional_of_le (f.leading_le (V*V) 5)
  have sub := f.leading_product V V 2 3
  rw [f.leading_second o] at sub
  have a : finrank k (Forms k 2 * f.leading V 3 : Submodule k (PlaneRing k)) ≤
      finrank k (f.leading (V*V) 5) := Submodule.finrank_mono sub
  have e := rank_split (orderSpace (V*V) ρ 6) (squareSpace V ρ).mkQ
  rw [Submodule.ker_mkQ,inf_eq_right.mpr (order_product V V ρ 3 3)] at e
  have r := f.leading_rank (V*V) 5
  have b : 10 ≤ finrank k (squareSpace V ρ) := f.square_lower o
  have h := f.fifth_bound o
  change finrank k (residualSpace V ρ) + finrank k (squareSpace V ρ) =
    finrank k (orderSpace (V*V) ρ (5+1)) at e
  omega

include o in
theorem residual_alternatives (d : Factor (f.leading V 3)) :
    finrank k (residualSpace V ρ) ≤ 1 ∨
    (finrank k (residualSpace V ρ) = 2 ∧
      ∃ x ∈ Forms k 1, x ≠ 0 ∧ ∀ t ∈ Forms k 1, x*t ∈ d.B) := by
  have h := f.residual_count o
  have high := (Nat.add_le_add_right d.lower (finrank k (residualSpace V ρ))).trans h
  have low := Quadrics.quartic_growth d.quad d.rank
  rcases le_or_gt (finrank k (residualSpace V ρ)) 1 with small|large
  · exact Or.inl small
  exact Or.inr ⟨by omega,low.2 (by omega)⟩

end Frame
end FanoThreefolds.PanelE.GenusTwelveRecognition
