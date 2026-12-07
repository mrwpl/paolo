import DelPezzo.CastelnuovoDegreeTwoRing
import StacksFrontier.AlgebraicGeometry.Curves.PlaneCurveGenus

open CategoryTheory AlgebraicGeometry MvPolynomial

namespace DelPezzo.WeightedQuartic

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k A B : Type*} [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

private theorem eval_grade {r n : ℕ} (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]
    {v : Fin r → A} (hv : ∀ i, v i ∈ 𝒜 1) (p : Forms k r n) :
    aeval v (p : MvPolynomial _ k) ∈ 𝒜 n :=
  GradedAlgebra.aeval_mem_grading_of_isWeightedHomogeneous 𝒜 (d := fun _ => 1) hv p.2

private theorem normalSpace_le {r n : ℕ} (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]
    {v : Fin r → A} (hv : ∀ i, v i ∈ 𝒜 1) {z : A} (hz : z ∈ 𝒜 2) :
    normalSpace (k := k) v z n ≤ 𝒜 n := by
  rintro _ ⟨p,q,hq,rfl⟩
  apply (𝒜 n).add_mem (eval_grade 𝒜 hv p)
  by_cases h : n < 2
  · simp [hq h]
  · have hh := SetLike.mul_mem_graded hz (eval_grade 𝒜 hv q)
    rwa [show 2+(n-2) = n by omega] at hh

private theorem lift_one_variable {r n : ℕ} (v : Fin r → A) (z a : A) (i : Fin r)
    (ha : a ∈ normalSpace (k := k) v z n) : v i * a ∈ normalSpace (k := k) v z (n+1) := by
  obtain ⟨p,q,hq,rfl⟩ := ha
  let p' : Forms k r (n+1) := ⟨(p : MvPolynomial _ _) * X i, p.2.mul (isHomogeneous_X k i)⟩
  by_cases hn : n < 2
  · rw [hq hn, Submodule.coe_zero, map_zero, mul_zero, add_zero]
    exact ⟨p',0,fun _ => rfl,by simp [p',mul_comm]⟩
  · let q' : Forms k r (n+1-2) := ⟨(q : MvPolynomial _ _) * X i, by
      have hh := q.2.mul (isHomogeneous_X k i)
      rwa [show n-2+1 = n+1-2 by omega] at hh⟩
    exact ⟨p',q',by omega,by simp [p',q']; ring⟩

/-- Lift the two ordinary member coordinates and its quadratic generator across a
regular hyperplane restriction. The added surface coordinate is the regular
hyperplane element. All elements have the two-term form already on the actual surface. -/
theorem lift_member_normal_forms (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]
    (ℬ : ℕ → Submodule k B) [GradedAlgebra ℬ] (H : WeightedSextic.HyperplaneRestriction 𝒜 ℬ)
    (b : Fin 2 → B) (y : B) (hb : ∀ i, b i ∈ ℬ 1) (hy : y ∈ ℬ 2)
    (hn : ∀ n, ℬ n ≤ normalSpace (k := k) b y n) :
    ∃ (v : Fin 3 → A) (z : A), (∀ j, v j ∈ 𝒜 1) ∧ z ∈ 𝒜 2 ∧
      ∀ n, 𝒜 n = normalSpace (k := k) v z n := by
  classical
  choose w hw hw' using fun i => H.onto 1 (b i) (hb i)
  obtain ⟨z,hz,hz'⟩ := H.onto 2 y hy
  let v : Fin 3 → A := Fin.cons (α := fun _ : Fin 3 => A) H.r w
  have hv (j : Fin 3) : v j ∈ 𝒜 1 := Fin.cases H.r_mem hw j
  have hp (p : MvPolynomial (Fin 2) k) : H.φ (aeval v (rename Fin.succ p)) = aeval b p := by
    have he : (H.φ.comp (aeval v)).comp (rename Fin.succ) = aeval b := by
      ext i
      simpa [v] using hw' i
    exact congrArg (fun t : MvPolynomial (Fin 2) k →ₐ[k] B => t p) he
  have lift (n : ℕ) (a : A) (ha : a ∈ 𝒜 n) :
      ∃ c ∈ normalSpace (k := k) v z n, H.φ c = H.φ a := by
    obtain ⟨p,q,hq,hval⟩ := hn n (H.graded n a ha)
    let p' : Forms k 3 n := ⟨rename Fin.succ p.1,MvPolynomial.IsHomogeneous.rename_isHomogeneous p.2⟩
    let q' : Forms k 3 (n-2) := ⟨rename Fin.succ q.1,MvPolynomial.IsHomogeneous.rename_isHomogeneous q.2⟩
    refine ⟨_, ⟨p',q',fun h => Subtype.ext (by simp [q',hq h]),rfl⟩,?_⟩
    change H.φ (aeval v (rename Fin.succ p.1) + z * aeval v (rename Fin.succ q.1)) = _
    rw [map_add,map_mul,hp,hp,hz',hval]
  refine ⟨v,z,hv,hz,fun n => le_antisymm ?_ (normalSpace_le 𝒜 hv hz)⟩
  induction n with
  | zero =>
    intro a ha
    obtain ⟨c,hc,he⟩ := lift 0 a ha
    have h := H.kernel_zero (a-c) ((𝒜 0).sub_mem ha (normalSpace_le 𝒜 hv hz hc)) (by simp [he])
    rw [sub_eq_zero.mp h]
    exact hc
  | succ n ih =>
    intro a ha
    obtain ⟨c,hc,he⟩ := lift (n+1) a ha
    obtain ⟨t,ht,hd⟩ := H.divisible n (a-c) ((𝒜 (n+1)).sub_mem ha (normalSpace_le 𝒜 hv hz hc))
      (by simp [he])
    rw [show a = H.r*t+c by rw [← hd,sub_add_cancel]]
    exact (normalSpace (k := k) v z (n+1)).add_mem (lift_one_variable v z t 0 (ih ht)) hc

private theorem change_quadratic_generator {r : ℕ} (v : Fin r → A) (z : A) (t : Forms k r 2) (n : ℕ) :
    normalSpace (k := k) v z n ≤ normalSpace (k := k) v (z - aeval v t.1) n := by
  rintro a ⟨p,q,hq,hval⟩
  by_cases hn : n < 2
  · exact ⟨p,0,fun _ => rfl,by simpa [hq hn] using hval⟩
  · let s : Forms k r n := ⟨t.1 * q.1, by
      have hh := t.2.mul q.2
      rwa [show 2+(n-2) = n by omega] at hh⟩
    exact ⟨p+s,q,hq,by rw [hval]; simp [s]; ring⟩

/-- Completing the square inside the actual section algebra retains the normal
forms in each degree. The resulting relation is a homogeneous ternary quartic. -/
theorem exists_short_quartic_presentation [CharZero k]
    (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] (v : Fin 3 → A) (z : A)
    (hv : ∀ j, v j ∈ 𝒜 1) (hz : z ∈ 𝒜 2) (hN : ∀ n, 𝒜 n = normalSpace (k := k) v z n) :
    ∃ (w : A) (F : Forms k 3 4), w ∈ 𝒜 2 ∧ w^2 = aeval v F.1 ∧
      ∀ n, 𝒜 n = normalSpace (k := k) v w n := by
  have hsq : z^2 ∈ normalSpace (k := k) v z 4 := by rw [← hN 4,pow_two]; exact SetLike.mul_mem_graded hz hz
  obtain ⟨p,q,_,he⟩ := hsq
  let t : Forms k 3 2 := (2:k)⁻¹ • q
  let F : Forms k 3 4 := p + ⟨t.1^2, by simpa using t.2.pow 2⟩
  let w := z - aeval v t.1
  have ht : (2:A) * aeval v t.1 = aeval v q.1 := by
    have h : (2:k) • t = q := by simp [t,smul_smul]
    have hh := congrArg (fun a : Forms k 3 2 => aeval v a.1) h
    simpa [Algebra.smul_def, _root_.map_ofNat] using hh
  have hw : w ∈ 𝒜 2 := (𝒜 2).sub_mem hz (eval_grade 𝒜 hv t)
  refine ⟨w,F,hw,?_,fun n => le_antisymm ((hN n).le.trans (change_quadratic_generator v z t n))
    (normalSpace_le 𝒜 hv hw)⟩
  change (z - aeval v t.1)^2 = _
  simp only [F,Submodule.coe_add,map_add,map_pow]
  linear_combination he - z * ht

private theorem twice_ternary_dimension (k : Type*) [Field k] (n : ℕ) :
    2 * (Module.finrank k (Forms k 3 n) : ℤ) = ((n:ℤ)+2)*((n:ℤ)+1) := by
  rw [MvPolynomial.finrank_homogeneousSubmodule, Fintype.card_fin, show 3+n-1 = n+2 by omega,
    Nat.choose_symm_add]
  have h := Nat.choose_succ_right_eq (n+2) 1
  rw [Nat.choose_one_right, show n+2-1=n+1 by omega] at h
  exact_mod_cast (show 2*(n+2).choose 2=(n+2)*(n+1) by simpa [mul_comm] using h)

private theorem eval_homogeneousComponent (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]
    {v : Fin 3 → A} (hv : ∀ j, v j ∈ 𝒜 1) (n : ℕ) (p : MvPolynomial (Fin 3) k) :
    GradedRing.proj 𝒜 n (aeval v p) = aeval v (homogeneousComponent n p) := by
  classical
  apply DirectSum.Decomposition.inductionOn (homogeneousSubmodule (Fin 3) k)
    (motive := fun p => GradedRing.proj 𝒜 n (aeval v p) = aeval v (homogeneousComponent n p))
    (by simp) (fun {i} p => ?_) (fun a b ha hb => by simp only [map_add,ha,hb]) p
  rw [homogeneousComponent_of_mem p.2,GradedRing.proj_apply]
  by_cases h : n = i
  · subst i
    rw [if_pos rfl,DirectSum.decompose_of_mem_same 𝒜 (eval_grade 𝒜 hv p)]
  · rw [if_neg h,map_zero,DirectSum.decompose_of_mem_ne 𝒜 (eval_grade 𝒜 hv p) (Ne.symm h)]

private theorem homogeneous_normal_form_unique (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]
    {v : Fin 3 → A} {w : A} (hv : ∀ j, v j ∈ 𝒜 1) (hw : w ∈ 𝒜 2)
    (hN : ∀ n, 𝒜 n = normalSpace (k := k) v w n) (hfinite : ∀ n, Module.Finite k (𝒜 n))
    (hdim : ∀ n, 2*(Module.finrank k (𝒜 n):ℤ)=(n:ℤ)*((n:ℤ)+1)*2+2)
    (n : ℕ) (p : Forms k 3 n) (q : Forms k 3 (n-2)) (hlo : n<2 → q=0)
    (he : aeval v p.1 + w*aeval v q.1 = 0) : p=0 ∧ q=0 := by
  letI (m : ℕ) : Module.Finite k (Forms k 3 m) :=
    Module.finite_of_finrank_pos (by
      rw [MvPolynomial.finrank_homogeneousSubmodule,Fintype.card_fin]
      exact Nat.choose_pos (by omega))
  letI := hfinite n
  let e := (aeval v : MvPolynomial (Fin 3) k →ₐ[k] A).toLinearMap
  by_cases h : n < 2
  · obtain rfl := hlo h
    let F := (e.domRestrict (Forms k 3 n)).codRestrict (𝒜 n) (eval_grade 𝒜 hv)
    have hs : Function.Surjective F := by
      intro a
      obtain ⟨b,c,hc,heq⟩ := (hN n).le a.2
      refine ⟨b,Subtype.ext ?_⟩
      change aeval v b.1 = a.1
      simpa only [hc h,Submodule.coe_zero,map_zero,mul_zero,add_zero] using heq.symm
    have hd : Module.finrank k (Forms k 3 n) = Module.finrank k (𝒜 n) := by
      have h₁ := twice_ternary_dimension k n
      have h₂ := hdim n
      rcases (show n=0 ∨ n=1 by omega) with rfl|rfl <;> norm_num at h₁ h₂ <;> omega
    have hF := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd (f := F)).mpr hs
    have hh : F p = F 0 := by
      apply Subtype.ext
      change aeval v p.1 = aeval v (0 : MvPolynomial (Fin 3) k)
      simpa only [Submodule.coe_zero,map_zero,mul_zero,add_zero] using he
    exact ⟨hF hh,rfl⟩
  · let E := (e.domRestrict (Forms k 3 n)).coprod
      (((Algebra.lmul k A w).comp e).domRestrict (Forms k 3 (n-2)))
    let F := E.codRestrict (𝒜 n) (fun r =>
      normalSpace_le 𝒜 hv hw (show E r ∈ normalSpace (k := k) v w n from ⟨r.1,r.2,by omega,rfl⟩))
    have hs : Function.Surjective F := by
      intro a
      obtain ⟨p',q',_,heq⟩ := (hN n).le a.2
      exact ⟨(p',q'),Subtype.ext heq.symm⟩
    have hd : Module.finrank k (Forms k 3 n × Forms k 3 (n-2)) = Module.finrank k (𝒜 n) := by
      rw [Module.finrank_prod]
      have d := hdim n
      have h₁ := twice_ternary_dimension k n
      have h₂ := twice_ternary_dimension k (n-2)
      rw [Nat.cast_sub (by omega : 2 ≤ n)] at h₂
      push_cast at h₂
      exact_mod_cast (show (Module.finrank k (Forms k 3 n):ℤ) + Module.finrank k (Forms k 3 (n-2)) =
        Module.finrank k (𝒜 n) by nlinarith)
    have hF := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd (f := F)).mpr hs
    have hpair : (p,q)=(0,0) := hF (Subtype.ext (by simpa [F,E,e] using he))
    exact ⟨congrArg Prod.fst hpair,congrArg Prod.snd hpair⟩

/-- Uniqueness of the two ordinary polynomial summands follows from the actual
surface Hilbert dimensions and the graded decomposition, including degrees zero and one. -/
theorem quartic_normal_form_unique (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]
    {v : Fin 3 → A} {w : A} (hv : ∀ j, v j ∈ 𝒜 1) (hw : w ∈ 𝒜 2)
    (hN : ∀ n, 𝒜 n = normalSpace (k := k) v w n) (hfinite : ∀ n, Module.Finite k (𝒜 n))
    (hdim : ∀ n, 2*(Module.finrank k (𝒜 n):ℤ)=(n:ℤ)*((n:ℤ)+1)*2+2)
    (p q : MvPolynomial (Fin 3) k) (he : aeval v p + w * aeval v q = 0) : p=0 ∧ q=0 := by
  let f (m : ℕ) (a : MvPolynomial (Fin 3) k) : Forms k 3 m :=
    ⟨homogeneousComponent m a,homogeneousComponent_mem m a⟩
  have hn (n : ℕ) :
      f n p = 0 ∧ (2 ≤ n → f (n-2) q = 0) := by
    have hcomp := congrArg (GradedRing.proj 𝒜 n) he
    rw [map_add,map_zero,eval_homogeneousComponent 𝒜 hv] at hcomp
    by_cases h : 2 ≤ n
    · have hz : GradedRing.proj 𝒜 n (w*aeval v q) = w*aeval v (homogeneousComponent (n-2) q) :=
        (DirectSum.coe_decompose_mul_of_left_mem_of_le 𝒜 hw h).trans
          (congrArg (w * ·) (eval_homogeneousComponent 𝒜 hv (n-2) q))
      rw [hz] at hcomp
      obtain ⟨hp,hq⟩ := homogeneous_normal_form_unique 𝒜 hv hw hN hfinite hdim n (f n p) (f (n-2) q)
        (by omega) hcomp
      exact ⟨hp,fun _ => hq⟩
    · have hz : GradedRing.proj 𝒜 n (w*aeval v q) = 0 :=
        DirectSum.coe_decompose_mul_of_left_mem_of_not_le 𝒜 hw h
      rw [hz,add_zero] at hcomp
      exact ⟨(homogeneous_normal_form_unique 𝒜 hv hw hN hfinite hdim n (f n p) 0 (fun _ => rfl)
        (by simpa [f] using hcomp)).1,fun hh => (h hh).elim⟩
  constructor
  · rw [← sum_homogeneousComponent p]
    exact Finset.sum_eq_zero fun n _ => congrArg Subtype.val (hn n).1
  · rw [← sum_homogeneousComponent q]
    apply Finset.sum_eq_zero
    intro n _
    have h := (hn (n+2)).2 (by omega)
    simpa [f] using congrArg Subtype.val h

/-- Every element of the full section algebra is a polynomial in the three linear
coordinates and the additional quadratic coordinate. -/
theorem quartic_eval_surjective (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]
    (v : Fin 3 → A) (w : A) (hN : ∀ n, 𝒜 n = normalSpace (k := k) v w n) :
    Function.Surjective (aeval (Fin.snoc v w) : MvPolynomial (Fin 4) k →ₐ[k] A) := by
  let e : MvPolynomial (Fin 4) k →ₐ[k] A := aeval (Fin.snoc v w)
  intro a
  change a ∈ e.range
  apply DirectSum.Decomposition.inductionOn 𝒜 (motive := fun x => x ∈ e.range)
    e.range.zero_mem (fun {n} x => ?_) (fun _ _ ha hb => e.range.add_mem ha hb) a
  obtain ⟨p,q,_,h⟩ := (hN n).le x.2
  refine ⟨rename Fin.castSucc p.1 + X 3 * rename Fin.castSucc q.1,?_⟩
  have hren (t : MvPolynomial (Fin 3) k) : e (rename Fin.castSucc t) = aeval v t := by
    rw [show e (rename Fin.castSucc t) = aeval (Fin.snoc v w ∘ Fin.castSucc) t from
      MvPolynomial.aeval_rename _ _ _, Fin.snoc_comp_castSucc]
  have hw : e (X (3 : Fin 4)) = w := by
    change aeval (Fin.snoc v w) (X (Fin.last 3)) = w
    rw [aeval_X,Fin.snoc_last]
  change e (rename Fin.castSucc p.1 + X 3 * rename Fin.castSucc q.1) = x.1
  rw [map_add,map_mul,hren,hren,hw]
  exact h.symm

end

end DelPezzo.WeightedQuartic
