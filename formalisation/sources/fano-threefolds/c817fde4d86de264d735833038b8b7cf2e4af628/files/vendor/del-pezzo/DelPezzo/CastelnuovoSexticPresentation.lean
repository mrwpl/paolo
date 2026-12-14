import DelPezzo.CastelnuovoDegreeOneRing
import DelPezzo.CastelnuovoHyperplaneBasis
import DelPezzo.CastelnuovoSexticNormalForm
import DelPezzo.CastelnuovoSexticQuotient
import DelPezzo.CastelnuovoWeightedSection

/-! The weighted presentation associated to a degree-one Cartier hyperplane section. -/

open MvPolynomial Stacks.GenusOneSectionRing
open scoped BigOperators

noncomputable section

namespace DelPezzo.WeightedSextic

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

variable {k A B : Type*} [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  {𝒜 : ℕ → Submodule k A} [GradedAlgebra 𝒜]
  {ℬ : ℕ → Submodule k B} [GradedAlgebra ℬ]

private def coeffDegree : Fin 5 → ℕ := ![5,3,1,2,0]

private def quinticTerms (x y : A) : Fin 5 → A := ![1,x,x^2,y,x*y]

private def quinticSpace (e : Binary k →ₐ[k] A) (x y : A) : Submodule k A where
  carrier := {a | ∃ P : Fin 5 → Binary k, (∀ i, (P i).IsHomogeneous (coeffDegree i)) ∧
    a = ∑ i, e (P i) * quinticTerms x y i}
  zero_mem' := ⟨0, fun i => isHomogeneous_zero (Fin 2) k (coeffDegree i), by simp⟩
  add_mem' := by
    rintro a b ⟨P,hP,rfl⟩ ⟨Q,hQ,rfl⟩
    exact ⟨P+Q, fun i => (hP i).add (hQ i), by simp [add_mul, Finset.sum_add_distrib]⟩
  smul_mem' := by
    rintro c a ⟨P,hP,rfl⟩
    refine ⟨c • P, fun i => (homogeneousSubmodule (Fin 2) k _).smul_mem c (hP i), ?_⟩
    simp [Finset.smul_sum, smul_mul_assoc]

private theorem quinticSpace_single (e : Binary k →ₐ[k] A) (x y : A) (t : Fin 5)
    (p : Binary k) (hp : p.IsHomogeneous (coeffDegree t)) :
    e p * quinticTerms x y t ∈ quinticSpace e x y := by
  classical
  refine ⟨fun i => if i=t then p else 0, ?_, ?_⟩
  · intro i
    change (if i=t then p else 0).IsHomogeneous (coeffDegree i)
    by_cases h : i=t
    · subst i
      simpa using hp
    · simpa only [if_neg h] using isHomogeneous_zero (Fin 2) k (coeffDegree i)
  · simp [apply_ite, ite_mul]

private theorem quintic_normal {r z x y : A} :
    normalSpan (k := k) r z x y 5 ≤ quinticSpace (aeval ![r,z]) x y := by
  apply Submodule.span_le.2
  rintro a ⟨i,j,l,q,hj,hd,rfl⟩
  let p : Binary k := X 0 ^ q * X 1 ^ l
  have hp : p.IsHomogeneous (q+l) := by
    simpa [p] using ((isHomogeneous_X k (0 : Fin 2)).pow q).mul
      ((isHomogeneous_X k (1 : Fin 2)).pow l)
  have H (t : Fin 5) (dt : q+l=coeffDegree t) (et : quinticTerms x y t = x^i*y^j) :
      r^q * (x^i*y^j*z^l) ∈ quinticSpace (k := k) (aeval ![r,z]) x y := by
    have hw := quinticSpace_single (aeval ![r,z]) x y t p (dt ▸ hp)
    simpa [p, et, mul_assoc, mul_left_comm, mul_comm] using hw
  rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
  · rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
    · exact H 0 (by change q+l=5; omega) (by simp [quinticTerms])
    · exact H 1 (by change q+l=3; omega) (by simp [quinticTerms])
    · exact H 2 (by change q+l=1; omega) (by simp [quinticTerms])
  · rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · exact H 3 (by change q+l=2; omega) (by simp [quinticTerms])
    · exact H 4 (by change q+l=0; omega) (by simp [quinticTerms])

/-- The degree-six relation lifts with a nonzero coefficient of the cube.
The terms divisible by one of the two degree-one coordinates are grouped
as five genuine binary forms. -/
theorem HyperplaneRestriction.exists_long_equation (H : HyperplaneRestriction 𝒜 ℬ)
    {z x y : A} (hz : z ∈ 𝒜 1) (hx : x ∈ 𝒜 2) (hy : y ∈ 𝒜 3)
    (hspan : 𝒜 5 = normalSpan H.r z x y 5) {a : k} (ha : a ≠ 0)
    {t : B} (ht : t ∈ ℬ 5) (he : H.φ y ^ 2 = a • (H.φ x ^ 3) + H.φ z * t) :
    ∃ l b v c d : Binary k, l.IsHomogeneous 1 ∧ b.IsHomogeneous 2 ∧
      v.IsHomogeneous 3 ∧ c.IsHomogeneous 4 ∧ d.IsHomogeneous 6 ∧
      y ^ 2 = algebraMap k A a * x ^ 3 + (aeval ![H.r,z]) b * x ^ 2 +
        (aeval ![H.r,z]) c * x + (aeval ![H.r,z]) d +
        ((aeval ![H.r,z]) l * x + (aeval ![H.r,z]) v) * y := by
  obtain ⟨t',ht',he'⟩ := H.onto 5 t ht
  let u := y^2 - a • x^3 - z*t'
  have hu : u ∈ 𝒜 6 := sub_mem (sub_mem (SetLike.pow_mem_graded 2 hy)
    ((𝒜 6).smul_mem a (SetLike.pow_mem_graded 3 hx))) (SetLike.mul_mem_graded hz ht')
  obtain ⟨v,hv,he''⟩ := H.divisible 5 u hu (by simp [u,he,he'])
  obtain ⟨P,hP,hv'⟩ := quintic_normal (hspan ▸ hv)
  obtain ⟨Q,hQ,ht''⟩ := quintic_normal (hspan ▸ ht')
  let F (i : Fin 5) : Binary k := X 0 * P i + X 1 * Q i
  have hF (i : Fin 5) : (F i).IsHomogeneous (1+coeffDegree i) :=
    ((isHomogeneous_X k 0).mul (hP i)).add ((isHomogeneous_X k 1).mul (hQ i))
  refine ⟨F 4,F 2,F 3,F 1,F 0,hF 4,hF 2,hF 3,hF 1,hF 0,?_⟩
  change y^2 - a • x^3 - z*t' = H.r*v at he''
  rw [hv',ht''] at he''
  simp only [Fin.sum_univ_succ, Finset.univ_unique, Finset.sum_singleton] at he''
  simp [quinticTerms, Algebra.smul_def] at he''
  simp [F]
  linear_combination he''

private theorem binary_grade {r z : A} (hr : r ∈ 𝒜 1) (hz : z ∈ 𝒜 1)
    {n : ℕ} {p : Binary k} (hp : p.IsHomogeneous n) : aeval ![r,z] p ∈ 𝒜 n :=
  GradedAlgebra.aeval_mem_grading_of_isWeightedHomogeneous 𝒜 (d := (1 : Fin 2 → ℕ))
    (fun i => by fin_cases i <;> assumption) hp

private theorem binary_on_hyperplane (H : HyperplaneRestriction 𝒜 ℬ) (z : A)
    {n : ℕ} {p : Binary k} (hp : p.IsHomogeneous n) :
    ∃ c : k, H.φ (aeval ![H.r,z] p) = c • H.φ z ^ n := by
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero => exact ⟨0,by simp⟩
  | add p q hp hq ihp ihq =>
    obtain ⟨a,ha⟩ := ihp
    obtain ⟨b,hb⟩ := ihq
    exact ⟨a+b,by simp [ha,hb,add_smul]⟩
  | monomial d c hd =>
    have hd' : d 0+d 1 = n := by simpa [Finsupp.weight_eq_sum, Fin.sum_univ_two] using hd
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    by_cases he : d 0 = 0
    · refine ⟨c,?_⟩
      have h : d 1 = n := by omega
      simp [he,h,Algebra.smul_def]
    · exact ⟨0,by simp [H.map_r,he]⟩

private theorem ord_binary_positive [Nontrivial B] (D : Data ℬ 1)
    (H : HyperplaneRestriction 𝒜 ℬ) {z : A} (hez : H.φ z = D.Z)
    {n : ℕ} (hn : 0 < n) {p : Binary k} (hp : p.IsHomogeneous n) :
    0 < D.ord (H.φ (aeval ![H.r,z] p)) := by
  obtain ⟨c,hc⟩ := binary_on_hyperplane H z hp
  rw [hc,hez]
  by_cases hc' : c = 0
  · simp [hc',D.ord_zero]
  · rw [D.ord_smul (D.Z_pow_mem n) hc', D.ord_Z_pow, one_mul]
    exact_mod_cast hn

private theorem ord_add_of_zero_pos [Nontrivial B] (D : Data ℬ 1)
    {n : ℕ} {b c : B} (hb : b ∈ ℬ n) (hc : c ∈ ℬ n) (hbo : D.ord b=0)
    (hco : 0 < D.ord c) : D.ord (b+c) = 0 := by
  by_contra hn
  have hpos : 0 < D.ord (b+c) := lt_of_le_of_ne (bot_le : (0 : ℕ∞) ≤ _) (Ne.symm hn)
  have h := D.min_le_ord_add (add_mem hb hc) (neg_mem hc)
  rw [add_neg_cancel_right, D.ord_neg hc, hbo] at h
  exact (not_lt_of_ge h) (lt_min hpos hco)

private theorem scalar_mem (c : k) {n : ℕ} {v : A} (h : v ∈ 𝒜 n) :
    algebraMap k A c * v ∈ 𝒜 n := by simpa [Algebra.smul_def] using (𝒜 n).smul_mem c h

private theorem ord_scaled [Nontrivial B] (D : Data ℬ 1) (c : k) (hc : c ≠ 0)
    {n : ℕ} {v : B} (hv : v ∈ ℬ n) :
    D.ord (algebraMap k B c * v) = D.ord v := by
  simpa [Algebra.smul_def] using D.ord_smul hv hc

/-- Short coordinates keep orders zero on the genus-one hyperplane. Thus the
curve monomial basis applies to the normalized coordinates themselves. -/
private theorem short_coordinates [CharZero k] [Nontrivial B]
    (H : HyperplaneRestriction 𝒜 ℬ) (D : Data ℬ 1)
    {z x y : A} (hz : z ∈ 𝒜 1) (hx : x ∈ 𝒜 2) (hy : y ∈ 𝒜 3)
    (hez : H.φ z = D.Z) (hxo : D.ord (H.φ x) = 0) (hyo : D.ord (H.φ y) = 0)
    {a : k} (ha : a ≠ 0) {l b v c d : Binary k}
    (hl : l.IsHomogeneous 1) (hb : b.IsHomogeneous 2) (hv : v.IsHomogeneous 3)
    (hc : c.IsHomogeneous 4) (hd : d.IsHomogeneous 6)
    (h : y ^ 2 = algebraMap k A a * x ^ 3 + aeval ![H.r,z] b * x ^ 2 +
      aeval ![H.r,z] c * x + aeval ![H.r,z] d + (aeval ![H.r,z] l * x + aeval ![H.r,z] v) * y) :
    ∃ (W : Equation k) (x' y' : A), x' ∈ 𝒜 2 ∧ y' ∈ 𝒜 3 ∧
      D.ord (H.φ x') = 0 ∧ D.ord (H.φ y') = 0 ∧
      y'^2 = x'^3 + aeval ![H.r,z] W.f * x' + aeval ![H.r,z] W.g := by
  let e : Binary k →ₐ[k] A := aeval ![H.r,z]
  obtain ⟨p,q,f,g,x',y',hp,hq,hf,hg,hx',hy',he,-,-⟩ :=
    exists_short_equation_coordinates e x y a ha l b v c d hl hb hv hc hd h
  let Q := algebraMap k A (1/2 : k) * e l * x + e q
  have hP : e p ∈ 𝒜 2 := binary_grade H.r_mem hz hp
  have hL : e l ∈ 𝒜 1 := binary_grade H.r_mem hz hl
  have hq' : e q ∈ 𝒜 3 := binary_grade H.r_mem hz hq
  have hL' : algebraMap k A (1/2 : k) * e l * x ∈ 𝒜 3 :=
    SetLike.mul_mem_graded (scalar_mem _ hL) hx
  have hQ : Q ∈ 𝒜 3 := add_mem hL' hq'
  have hLpos : 0 < D.ord (H.φ (algebraMap k A (1/2 : k) * e l * x)) := by
    rw [map_mul, map_mul, AlgHom.commutes, D.ord_mul
      (scalar_mem (1/2 : k) (H.graded _ _ hL)) (H.graded _ _ hx),
      ord_scaled D _ (by norm_num) (H.graded _ _ hL), hxo, add_zero]
    exact ord_binary_positive D H hez (by decide) hl
  have hQpos : 0 < D.ord (H.φ Q) := by
    rw [show H.φ Q = H.φ (algebraMap k A (1/2 : k) * e l * x) + H.φ (e q) from map_add ..]
    exact (lt_min hLpos (ord_binary_positive D H hez (by decide) hq)).trans_le
      (D.min_le_ord_add (H.graded _ _ hL') (H.graded _ _ hq'))
  refine ⟨⟨f,g,hf,hg⟩,x',y',by simpa only [hx'] using add_mem (scalar_mem a hx) hP,
    by simpa only [hy'] using scalar_mem a (sub_mem hy hQ),?_,?_,he⟩
  · rw [hx',map_add,map_mul,AlgHom.commutes]
    exact ord_add_of_zero_pos D (scalar_mem _ (H.graded _ _ hx)) (H.graded _ _ hP)
      ((ord_scaled D _ ha (H.graded _ _ hx)).trans hxo)
      (ord_binary_positive D H hez (by decide) hp)
  · change D.ord (H.φ y') = 0
    rw [show y' = algebraMap k A a * (y-Q) from hy',map_mul,AlgHom.commutes,
      ord_scaled D _ ha (H.graded _ _ (sub_mem hy hQ)),map_sub,sub_eq_add_neg]
    exact ord_add_of_zero_pos D (H.graded _ _ hy) (neg_mem (H.graded _ _ hQ)) hyo
      (by rw [D.ord_neg (H.graded _ _ hQ)]; exact hQpos)

/-- Genuine short Weierstrass coordinates on the graded surface algebra.
The monomials with third-weight coordinate exponent at most one form a
graded basis, including all powers of the hyperplane section. -/
theorem HyperplaneRestriction.exists_short_normal_basis [CharZero k] [Nontrivial B]
    (H : HyperplaneRestriction 𝒜 ℬ) (D : Data ℬ 1) :
    ∃ (W : Equation k) (z x y : A), z ∈ 𝒜 1 ∧ x ∈ 𝒜 2 ∧ y ∈ 𝒜 3 ∧
      y^2 = x^3 + aeval ![H.r,z] W.f * x + aeval ![H.r,z] W.g ∧
      (∀ n, 𝒜 n = normalSpan H.r z x y n) ∧
      LinearIndependent k (fun t : ℕ × {p : ℕ × ℕ × ℕ // p.2.1 ≤ 1} =>
        H.r^t.1 * (x^t.2.1.1 * y^t.2.1.2.1 * z^t.2.1.2.2)) := by
  obtain ⟨xb,hxb,yb,hyb,hxo,hyo,hspan,-⟩ := GenusOneDegreeOne.exists_weighted_monomial_basis D
  obtain ⟨c,hc,t,ht,het⟩ := GenusOneDegreeOne.exists_leading_cubic_coefficient D hxb hyb hxo hyo
  obtain ⟨z,hz,hz'⟩ := H.onto 1 D.Z D.Z_mem
  obtain ⟨x,hx,hx'⟩ := H.onto 2 xb hxb
  obtain ⟨y,hy,hy'⟩ := H.onto 3 yb hyb
  obtain ⟨l,b,v,c₄,d,hl,hb,hv,hc₄,hd,he⟩ := H.exists_long_equation hz hx hy
    (H.span_normal hz hx hy (by simpa [hz',hx',hy'] using hspan) 5) hc ht
    (by simpa [hz',hx',hy'] using het)
  obtain ⟨W,x',y',hX,hY,hXo,hYo,hW⟩ := short_coordinates H D hz hx hy hz'
    (by simpa [hx'] using hxo) (by simpa [hy'] using hyo) hc hl hb hv hc₄ hd he
  refine ⟨W,z,x',y',hz,hX,hY,hW,fun n => H.span_normal hz hX hY ?_ n,?_⟩
  · intro n
    simpa [hz'] using GenusOneDegreeOne.span_normal_monomials D
      (H.graded _ _ hX) (H.graded _ _ hY) hXo hYo n
  · apply H.linearIndependent_pow_mul (fun t : {p : ℕ × ℕ × ℕ // p.2.1 ≤ 1} =>
      x'^t.1.1 * y'^t.1.2.1 * z^t.1.2.2)
    simpa only [map_mul,map_pow,hz'] using GenusOneDegreeOne.linearIndependent_normal_monomials D
      (H.graded _ _ hX) (H.graded _ _ hY) hXo hYo

private abbrev Exponents := Fin 3 →₀ ℕ

private def normalIndex : Exponents ⊕ Exponents → ℕ × {p : ℕ × ℕ × ℕ // p.2.1 ≤ 1}
  | .inl d => (d 0,⟨(d 2,0,d 1), Nat.zero_le 1⟩)
  | .inr d => (d 0,⟨(d 2,1,d 1), le_rfl⟩)

private theorem normalIndex_injective : Function.Injective normalIndex := by
  intro a b h
  have h₀ := congrArg Prod.fst h
  have h₁ := congrArg (fun t => t.2.1.2.2) h
  have h₂ := congrArg (fun t => t.2.1.1) h
  have h₃ := congrArg (fun t => t.2.1.2.1) h
  cases a <;> cases b <;> simp only [normalIndex] at h₀ h₁ h₂ h₃ ⊢
  all_goals first | contradiction | (congr 1; ext i; fin_cases i <;> assumption)

private lemma normal_pair_unique {r z x y : A}
    (hli : LinearIndependent k (fun t : ℕ × {p : ℕ × ℕ × ℕ // p.2.1 ≤ 1} =>
      r^t.1 * (x^t.2.1.1 * y^t.2.1.2.1 * z^t.2.1.2.2)))
    (p q : MvPolynomial (Fin 3) k) (h : aeval ![r,z,x] p + y * aeval ![r,z,x] q = 0) :
    p = 0 ∧ q = 0 := by
  classical
  let e : MvPolynomial (Fin 3) k →ₐ[k] A := aeval ![r,z,x]
  let m (d : Exponents) := e (monomial d (1 : k))
  let v : Exponents ⊕ Exponents → A := Sum.elim m (fun d => y*m d)
  have heval (d : Exponents) : m d = r^(d 0)*z^(d 1)*x^(d 2) := by
    simp [m,e,aeval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),Fin.prod_univ_three]
  have hv : LinearIndependent k v := by
    convert hli.comp normalIndex normalIndex_injective using 1
    funext d
    cases d <;> simp [v,normalIndex,heval,Function.comp_def,mul_assoc,mul_left_comm,mul_comm]
  have hsum (P : MvPolynomial (Fin 3) k) : ∑ d ∈ P.support, P.coeff d • m d = e P := by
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

private lemma eval_onto_of_normal_span {r z x y : A}
    (hspan : ∀ n, 𝒜 n = normalSpan r z x y n) :
    Function.Surjective (aeval ![r,z,x,y] : Ambient k →ₐ[k] A) := by
  let e : Ambient k →ₐ[k] A := aeval ![r,z,x,y]
  have hle (n) : 𝒜 n ≤ e.range.toSubmodule := by
    rw [hspan n]
    apply Submodule.span_le.2
    rintro a ⟨i,j,l,q,_,_,rfl⟩
    exact ⟨X 0 ^ q * (X 2 ^ i * X 3 ^ j * X 1 ^ l),by simp [e]⟩
  intro a
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => exact ⟨0,map_zero _⟩
  | homogeneous b => exact hle _ b.2
  | add a b ha hb =>
    obtain ⟨p,rfl⟩ := ha
    obtain ⟨q,rfl⟩ := hb
    exact ⟨p+q,map_add _ _ _⟩

/-- The graded surface algebra with a regular degree-one genus-one
hyperplane is the homogeneous coordinate ring of an actual short sextic
in weights (1,1,2,3). Both directions of the isomorphism preserve degrees. -/
theorem exists_section_presentation [CharZero k] [Nontrivial B]
    (H : HyperplaneRestriction 𝒜 ℬ) (D : Data ℬ 1) :
    ∃ (W : Equation k) (e : (Ambient k ⧸ W.relationIdeal.toIdeal) ≃ₐ[k] A),
      (∀ n b, b ∈ W.grading n → e b ∈ 𝒜 n) ∧
      (∀ n a, a ∈ 𝒜 n → e.symm a ∈ W.grading n) := by
  obtain ⟨W,z,x,y,hz,hx,hy,hW,hspan,hli⟩ := H.exists_short_normal_basis D
  let v : Fin 4 → A := ![H.r,z,x,y]
  let first : Binary k →ₐ[k] MvPolynomial (Fin 3) k := rename Fin.castSucc
  let F : MvPolynomial (Fin 3) k := X 2 ^ 3 + first W.f * X 2 + first W.g
  have h₁ (p : Binary k) : rename Fin.castSucc (first p) = binaryInclusion k p := by
    have h' : (rename Fin.castSucc).comp first = binaryInclusion k := by
      change (rename Fin.castSucc).comp (rename Fin.castSucc) =
        (aeval ![X 0,X 1] : Binary k →ₐ[k] Ambient k)
      ext i
      fin_cases i <;> simp
    exact AlgHom.congr_fun h' p
  have h₂ (p : Binary k) : aeval ![H.r,z,x] (first p) = aeval ![H.r,z] p := by
    have h' : (aeval ![H.r,z,x] : MvPolynomial (Fin 3) k →ₐ[k] A).comp first =
        aeval ![H.r,z] := by ext i; fin_cases i <;> simp [first]
    exact AlgHom.congr_fun h' p
  have hv : (fun i : Fin 3 => v i.castSucc) = ![H.r,z,x] := by funext i; fin_cases i <;> rfl
  refine ⟨W,exists_graded_equiv_of_monic_last 𝒜 weights W.relationIdeal F ?_ v ?_ ?_
    (eval_onto_of_normal_span hspan) ?_⟩
  · change Ideal.span {W.relation} = _
    congr 2
    simp [Equation.relation,F,h₁] <;> rfl
  · intro i
    fin_cases i <;> first | exact H.r_mem | exact hz | exact hx | exact hy
  · rw [hv]
    simpa [F,v,h₂] using hW
  · rw [hv]
    exact normal_pair_unique hli

end DelPezzo.WeightedSextic
