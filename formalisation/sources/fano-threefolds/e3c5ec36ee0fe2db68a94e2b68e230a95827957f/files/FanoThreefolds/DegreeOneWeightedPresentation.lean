import FanoThreefolds.DegreeOneRecognitionTarget
import FanoThreefolds.DegreeOneSectionRingProof
import FanoThreefolds.DegreeOneCurveData
import FanoThreefolds.DegreeOneCurveRing
import FanoThreefolds.DegreeOneTwoCutSpan
import FanoThreefolds.DegreeOneTwoCutIndependence
import FanoThreefolds.DegreeOneMonicKernel
import FanoThreefolds.DegreeOneNormalForm
import FanoThreefolds.DegreeOneGradedQuotient

open MvPolynomial Stacks.GenusOneSectionRing
open FanoThreefolds.DegreeOnePreparation FanoThreefolds.DegreeOneResume
open scoped BigOperators

namespace FanoThreefolds.PanelB.DegreeOne

noncomputable section

attribute [local instance] MvPolynomial.weightedGradedAlgebra

variable {k A B T : Type*} [Field k] [CommRing A] [CommRing B] [CommRing T]
  [Algebra k A] [Algebra k B] [Algebra k T]
  {𝒜 : ℕ → Submodule k A} [GradedAlgebra 𝒜]
  {ℬ : ℕ → Submodule k B} [GradedAlgebra ℬ]
  {𝒯 : ℕ → Submodule k T} [GradedAlgebra 𝒯]

private abbrev CurveIndex := {p : ℕ × ℕ × ℕ // p.2.1 ≤ 1}
private abbrev LiftIndex := ℕ × ℕ × CurveIndex
private def curveDegree (t : CurveIndex) := 2*t.1.1 + 3*t.1.2.1 + t.1.2.2
private def curveMonomial (z x y : A) (t : CurveIndex) := x^t.1.1 * y^t.1.2.1 * z^t.1.2.2
private def liftedMonomial (r s z x y : A) (t : LiftIndex) :=
  r^t.1 * (s^t.2.1 * curveMonomial z x y t.2.2)
private def normalSet (r s z x y : A) (n : ℕ) : Set A :=
  liftedNormalSet (fun p : ℕ × CurveIndex => p.1 + curveDegree p.2) r
    (fun p => s^p.1 * curveMonomial z x y p.2) n

/-- Lift the point-section basis through both regular homogeneous kernels. The
three error terms in the quadratic relation are quintics multiplied by the
three degree-one generators. -/
private theorem liftCurveBasis [Nontrivial T] (H : RegularHyperplaneRestriction 𝒜 ℬ)
    (K : RegularHyperplaneRestriction ℬ 𝒯) (D : Data 𝒯 1) :
    ∃ s ∈ 𝒜 1, ∃ z ∈ 𝒜 1, ∃ x ∈ 𝒜 2, ∃ y ∈ 𝒜 3,
      (∀ n, 𝒜 n = Submodule.span k (normalSet H.r s z x y n)) ∧
      LinearIndependent k (liftedMonomial H.r s z x y) ∧
      ∃ c : k, c ≠ 0 ∧ ∃ a ∈ 𝒜 5, ∃ b ∈ 𝒜 5, ∃ t ∈ 𝒜 5,
        y^2 = c • x^3 + H.r*a + s*b + z*t := by
  obtain ⟨x₀,hx₀,y₀,hy₀,hxo,hyo,span₀,li₀⟩ := GenusOneDegreeOne.exists_weighted_monomial_basis D
  obtain ⟨c,hc,t₀,ht₀,rel₀⟩ := GenusOneDegreeOne.exists_leading_cubic_coefficient D hx₀ hy₀ hxo hyo
  have liftBoth {n : ℕ} {v : T} (hv : v ∈ 𝒯 n) : ∃ a ∈ 𝒜 n, K.φ (H.φ a) = v := by
    obtain ⟨b,hb,rfl⟩ := K.onto _ _ hv
    obtain ⟨a,ha,rfl⟩ := H.onto _ _ hb
    exact ⟨a,ha,rfl⟩
  obtain ⟨s,hs,hs'⟩ := H.onto _ _ K.r_mem
  obtain ⟨z,hz,hz'⟩ := liftBoth D.Z_mem
  obtain ⟨x,hx,hx'⟩ := liftBoth hx₀
  obtain ⟨y,hy,hy'⟩ := liftBoth hy₀
  obtain ⟨t,ht,ht'⟩ := liftBoth ht₀
  refine ⟨s,hs,z,hz,x,hx,y,hy,?_,?_,c,hc,?_⟩
  · apply span_across_two_cuts H.toSpanningRestriction K.toSpanningRestriction s hs hs'
    · intro i
      simpa [curveMonomial,curveDegree,nsmul_eq_mul,Nat.mul_comm] using
        SetLike.mul_mem_graded (SetLike.mul_mem_graded (SetLike.pow_mem_graded i.1.1 hx)
          (SetLike.pow_mem_graded i.1.2.1 hy)) (SetLike.pow_mem_graded i.1.2.2 hz)
    · intro n
      rw [span₀ n]
      congr 1
      ext v
      constructor
      · rintro ⟨i,j,l,hj,hd,rfl⟩
        exact ⟨⟨(i,j,l),hj⟩,hd,by simp [curveMonomial,RegularHyperplaneRestriction.toSpanningRestriction,hx',hy',hz']⟩
      · rintro ⟨⟨⟨i,j,l⟩,hj⟩,hd,rfl⟩
        exact ⟨i,j,l,hj,hd,by simp [curveMonomial,RegularHyperplaneRestriction.toSpanningRestriction,hx',hy',hz']⟩
  · apply linearIndependent_across_two_cuts H K s hs' (curveMonomial z x y)
    simpa only [curveMonomial,map_mul,map_pow,hx',hy',hz'] using li₀
  · let u := y^2 - c • x^3 - z*t
    have hu : u ∈ 𝒜 6 := sub_mem (sub_mem (SetLike.pow_mem_graded 2 hy)
      ((𝒜 6).smul_mem c (SetLike.pow_mem_graded 3 hx))) (SetLike.mul_mem_graded hz ht)
    obtain ⟨b₁,hb₁,he₁⟩ := K.divisible 5 (H.φ u) (H.graded _ _ hu)
      (by simp [u,hx',hy',hz',ht',rel₀])
    obtain ⟨b,hb,hb'⟩ := H.onto _ _ hb₁
    have hsb := SetLike.mul_mem_graded hs hb
    obtain ⟨a,ha,he⟩ := H.divisible 5 (u-s*b) (sub_mem hu hsb)
      (by simp [hs',hb',he₁])
    exact ⟨a,ha,b,hb,t,ht,by dsimp only [u] at he; linear_combination he⟩

private abbrev Exponents := Fin 4 →₀ ℕ
private def normalIndex : Exponents ⊕ Exponents → LiftIndex
  | .inl d => (d 0,d 1,⟨(d 3,0,d 2), Nat.zero_le 1⟩)
  | .inr d => (d 0,d 1,⟨(d 3,1,d 2), le_rfl⟩)

private theorem normalIndex_injective : Function.Injective normalIndex := by
  intro a b h
  have h₀ := congrArg Prod.fst h
  have h₁ := congrArg (fun t => t.2.1) h
  have h₂ := congrArg (fun t => t.2.2.1.2.2) h
  have h₃ := congrArg (fun t => t.2.2.1.1) h
  have h₄ := congrArg (fun t => t.2.2.1.2.1) h
  cases a <;> cases b <;> simp only [normalIndex] at h₀ h₁ h₂ h₃ h₄ ⊢
  all_goals first | contradiction | (congr 1; ext i; fin_cases i <;> assumption)

private lemma normal_pair_unique {r s z x y : A}
    (hli : LinearIndependent k (liftedMonomial r s z x y))
    (p q : MvPolynomial (Fin 4) k) (h : aeval ![r,s,z,x] p + y * aeval ![r,s,z,x] q = 0) :
    p = 0 ∧ q = 0 := by
  classical
  let e : MvPolynomial (Fin 4) k →ₐ[k] A := aeval ![r,s,z,x]
  let m (d : Exponents) := e (monomial d (1 : k))
  let v : Exponents ⊕ Exponents → A := Sum.elim m (fun d => y*m d)
  have heval (d : Exponents) : m d = r^(d 0)*s^(d 1)*z^(d 2)*x^(d 3) := by
    simp [m,e,aeval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),Fin.prod_univ_succ,mul_assoc]
  have hv : LinearIndependent k v := by
    convert hli.comp normalIndex normalIndex_injective using 1
    funext d
    cases d <;> simp [v,normalIndex,liftedMonomial,curveMonomial,heval,Function.comp_def,mul_assoc,mul_left_comm,mul_comm]
  have hsum (P : MvPolynomial (Fin 4) k) : ∑ d ∈ P.support, P.coeff d • m d = e P := by
    conv_rhs => rw [P.as_sum]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [show m i = e (monomial i 1) from rfl, ← map_smul, smul_monomial, smul_eq_mul, mul_one]
  let c : Exponents ⊕ Exponents → k := Sum.elim p.coeff q.coeff
  have hs : ∑ i ∈ p.support.disjSum q.support, c i • v i = 0 := by
    rw [Finset.sum_disjSum]
    change (∑ d ∈ p.support, p.coeff d • m d) + (∑ d ∈ q.support, q.coeff d • (y*m d)) = 0
    rw [hsum]
    calc
      _ = e p + y * e q := by
        apply congrArg (e p + ·)
        rw [← hsum q, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro d _
        simp only [Algebra.smul_def]
        ring
      _ = 0 := h
  have hcoeff := linearIndependent_iff'.1 hv _ _ hs
  constructor
  · ext d
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    by_contra hd
    exact hd (hcoeff (.inl d) (Finset.inl_mem_disjSum.mpr (mem_support_iff.mpr hd)))
  · ext d
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    by_contra hd
    exact hd (hcoeff (.inr d) (Finset.inr_mem_disjSum.mpr (mem_support_iff.mpr hd)))

private lemma eval_onto_of_normal_span {r s z x y : A}
    (hspan : ∀ n, 𝒜 n = Submodule.span k (normalSet r s z x y n)) :
    Function.Surjective (aeval ![r,s,z,x,y] : MvPolynomial (Fin 5) k →ₐ[k] A) := by
  let e : MvPolynomial (Fin 5) k →ₐ[k] A := aeval ![r,s,z,x,y]
  have hle (n) : 𝒜 n ≤ e.range.toSubmodule := by
    rw [hspan n]
    apply Submodule.span_le.2
    rintro a ⟨⟨b,⟨⟨i,j,l⟩,hj⟩⟩,a,_,rfl⟩
    exact ⟨X 0 ^ a * (X 1 ^ b * (X 3 ^ i * X 4 ^ j * X 2 ^ l)),by simp [e,curveMonomial]⟩
  intro a
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => exact ⟨0,map_zero _⟩
  | homogeneous b => exact hle _ b.2
  | add a b ha hb =>
    obtain ⟨p,rfl⟩ := ha
    obtain ⟨q,rfl⟩ := hb
    exact ⟨p+q,map_add _ _ _⟩

private abbrev CoeffPoly (k : Type*) [Field k] := MvPolynomial (Fin 4) k
private abbrev inc : CoeffPoly k →ₐ[k] MvPolynomial (Fin 5) k := rename Fin.castSucc
private abbrev grade (p : CoeffPoly k) (n : ℕ) := (inc p).IsWeightedHomogeneous sexticWeights n

/-- A lifted quintic uses the last variable at most once. -/
private theorem quintic_representation {r s z x y : A} {a : A}
    (ha : a ∈ Submodule.span k (normalSet r s z x y 5)) :
    ∃ p q : CoeffPoly k, grade p 5 ∧ grade q 2 ∧
      a = aeval ![r,s,z,x] p + aeval ![r,s,z,x] q * y := by
  induction ha using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨⟨b,⟨⟨i,j,l⟩,hj⟩⟩,a,hd,rfl⟩ := hb
    change a + (b + (2*i+3*j+l)) = 5 at hd
    change j ≤ 1 at hj
    let P : CoeffPoly k := X 0^a * (X 1^b * (X 3^i * X 2^l))
    have hP : grade P (a+(b+(2*i+l))) := by
      change (rename Fin.castSucc P).IsWeightedHomogeneous _ _
      simp only [P,map_pow,map_mul,rename_X]
      simpa [sexticWeights,nsmul_eq_mul,Nat.mul_comm] using
        (((isWeightedHomogeneous_X (R := k) sexticWeights (0 : Fin 5)).pow a).mul
          (((isWeightedHomogeneous_X (R := k) sexticWeights (1 : Fin 5)).pow b).mul
            (((isWeightedHomogeneous_X (R := k) sexticWeights (3 : Fin 5)).pow i).mul
              ((isWeightedHomogeneous_X (R := k) sexticWeights (2 : Fin 5)).pow l))))
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
    · refine ⟨P,0,by simpa only [show a+(b+(2*i+l)) = 5 by omega] using hP,?_,?_⟩
      · simpa [grade] using isWeightedHomogeneous_zero k sexticWeights 2
      · simp [P,curveMonomial]
    · refine ⟨0,P,?_,by simpa only [show a+(b+(2*i+l)) = 2 by omega] using hP,?_⟩
      · simpa [grade] using isWeightedHomogeneous_zero k sexticWeights 5
      · simp [P,curveMonomial,mul_comm,mul_left_comm,mul_assoc]
  | zero => exact ⟨0,0,by simpa [grade] using isWeightedHomogeneous_zero k sexticWeights 5,
      by simpa [grade] using isWeightedHomogeneous_zero k sexticWeights 2,by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨p,q,hp,hq,rfl⟩ := ha
    obtain ⟨p',q',hp',hq',rfl⟩ := hb
    exact ⟨p+p',q+q',by simpa [grade] using hp.add hp',by simpa [grade] using hq.add hq',
      by simp [add_mul]; ring⟩
  | smul t a _ ha =>
    obtain ⟨p,q,hp,hq,rfl⟩ := ha
    refine ⟨C t*p,C t*q,?_,?_,?_⟩
    · simpa [grade,inc] using (isWeightedHomogeneous_C sexticWeights t).mul hp
    · simpa [grade,inc] using (isWeightedHomogeneous_C sexticWeights t).mul hq
    · simp [Algebra.smul_def,mul_add,mul_assoc]

/-- The two restrictions give a five-variable homogeneous hypersurface presentation
of the original ring. Both distinguished coefficients are read from the equation. -/
theorem presentation_of_two_restrictions [Nontrivial T] (H : RegularHyperplaneRestriction 𝒜 ℬ)
    (K : RegularHyperplaneRestriction ℬ 𝒯) (D : Data 𝒯 1) :
    ∃ W : SexticEquation k,
      W.polynomial.coeff (Finsupp.single 3 3) ≠ 0 ∧ W.polynomial.coeff (Finsupp.single 4 2) ≠ 0 ∧
      ∃ e : W.coordinateRing ≃ₐ[k] A, (∀ n b, b ∈ W.grading n → e b ∈ 𝒜 n) ∧
        (∀ n a, a ∈ 𝒜 n → e.symm a ∈ W.grading n) := by
  obtain ⟨s,hs,z,hz,x,hx,y,hy,span,li,c,hc,a,ha,b,hb,t,ht,rel⟩ := liftCurveBasis H K D
  obtain ⟨p₀,q₀,hp₀,hq₀,ea⟩ := quintic_representation ((span 5) ▸ ha)
  obtain ⟨p₁,q₁,hp₁,hq₁,eb⟩ := quintic_representation ((span 5) ▸ hb)
  obtain ⟨p₂,q₂,hp₂,hq₂,et⟩ := quintic_representation ((span 5) ▸ ht)
  let P : CoeffPoly k := C c*X 3^3 + X 0*p₀ + X 1*p₁ + X 2*p₂
  let Q : CoeffPoly k := X 0*q₀ + X 1*q₁ + X 2*q₂
  let V (i : Fin 5) := isWeightedHomogeneous_X (R := k) sexticWeights i
  let f : MvPolynomial (Fin 5) k := X 4^2 - (inc P + inc Q * X 4)
  have hpoly : f = X 4^2 - (C c * X 3^3 + X 0*(inc p₀ + inc q₀*X 4) +
      X 1*(inc p₁ + inc q₁*X 4) + X 2*(inc p₂ + inc q₂*X 4)) := by
    simp [f,P,Q,inc]; ring
  let W : SexticEquation k := ⟨f,by
    rw [hpoly]
    exact ((V 4).pow 2).sub (((((isWeightedHomogeneous_C sexticWeights c).mul ((V 3).pow 3)).add
      ((V 0).mul (hp₀.add (hq₀.mul (V 4))))).add
      ((V 1).mul (hp₁.add (hq₁.mul (V 4))))).add ((V 2).mul (hp₂.add (hq₂.mul (V 4)))))⟩
  refine ⟨W,?_,?_,?_⟩
  · change f.coeff _ ≠ 0
    rw [hpoly]
    simp [coeff_X_mul',coeff_single_X_pow,hc]
  · change f.coeff _ ≠ 0
    rw [hpoly]
    simp [coeff_X_mul',coeff_single_X_pow]
  let v : Fin 5 → A := ![H.r,s,z,x,y]
  have first : (fun i : Fin 4 => v i.castSucc) = ![H.r,s,z,x] := by funext i; fin_cases i <;> rfl
  apply exists_graded_equiv_of_monic_last 𝒜 sexticWeights W.ideal P Q rfl v
  · intro i
    fin_cases i <;> first | exact H.r_mem | exact hs | exact hz | exact hx | exact hy
  · rw [first]
    change y^2 = _
    rw [ea,eb,et,Algebra.smul_def] at rel
    simp [P,Q,v]
    linear_combination rel
  · exact eval_onto_of_normal_span span
  · rw [first]
    exact normal_pair_unique li

end
end FanoThreefolds.PanelB.DegreeOne
