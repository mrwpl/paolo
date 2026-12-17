import FanoThreefolds.LowGenusQuadraticPairPrime
import FanoThreefolds.LowGenusQuadraticCone

/-! Cubic residual equations on a factorial quadric. The grading and
degree polynomial follow the quadratic argument in LowGenusGradedFactors. -/

open scoped DirectSum Polynomial
universe u v
namespace FanoThreefolds.PanelE.GenusEightRecognition.Cubic

section Degree
variable {R : Type*} [CommRing R] (G : ℕ → AddSubgroup R) [GradedRing G]

/-- Put the degree of a homogeneous element into a separate polynomial variable.
Evaluation at one recovers the original element. -/
private noncomputable def degreePolynomial : R →+* R[X] :=
  (DirectSum.toSemiring
    (fun d => (Polynomial.monomial d : R →ₗ[R] R[X]).toAddMonoidHom.comp (G d).subtype)
    (by exact Polynomial.monomial_zero_one)
    (by intro i j a b; exact (Polynomial.monomial_mul_monomial i j (a : R) (b : R)).symm)).comp
      (DirectSum.decomposeRingEquiv G).toRingHom

private theorem degreePolynomial_homogeneous {d : ℕ} {a : R} (h : a ∈ G d) :
    degreePolynomial G a = Polynomial.monomial d a := by
  have e : (DirectSum.decomposeRingEquiv G).toRingHom a =
      DirectSum.of (fun i => ↥(G i)) d ⟨a,h⟩ := DirectSum.decompose_of_mem G h
  let terms (n : ℕ) : G n →+ R[X] :=
    (Polynomial.monomial n : R →ₗ[R] R[X]).toAddMonoidHom.comp (G n).subtype
  rw [degreePolynomial, RingHom.comp_apply, e]
  change DirectSum.toAddMonoid terms (DirectSum.of (fun i => ↥(G i)) d ⟨a,h⟩) = terms d ⟨a,h⟩
  exact DirectSum.toAddMonoid_of terms d ⟨a,h⟩

private theorem degreePolynomial_one (a : R) : (degreePolynomial G a).eval 1 = a := by
  refine DirectSum.Decomposition.inductionOn G (motive := fun a => (degreePolynomial G a).eval 1 = a)
    (by simp) ?_ ?_ a
  · intro i x
    rw [degreePolynomial_homogeneous G x.property, Polynomial.eval_monomial]
    simp
  · intro x y hx hy
    simp only [map_add, Polynomial.eval_add, hx, hy]

private theorem degreePolynomial_coeff (n : ℕ) (a : R) : (degreePolynomial G a).coeff n ∈ G n := by
  refine DirectSum.Decomposition.inductionOn G (motive := fun a => (degreePolynomial G a).coeff n ∈ G n)
    (by simp) ?_ ?_ a
  · intro i x
    rw [degreePolynomial_homogeneous G x.property, Polynomial.coeff_monomial]
    split_ifs with e
    · subst n
      exact x.property
    · exact zero_mem _
  · intro x y hx hy
    simpa only [map_add, Polynomial.coeff_add] using (G n).add_mem hx hy

private theorem degreePolynomial_constant {a : R} (h : (degreePolynomial G a).natDegree = 0) :
    a ∈ G 0 := by
  have eq := congrArg (Polynomial.eval (1 : R)) (Polynomial.eq_C_of_natDegree_eq_zero h)
  rw [degreePolynomial_one,Polynomial.eval_C] at eq
  exact (congrArg (fun z => z ∈ G 0) eq).mpr (degreePolynomial_coeff G 0 a)


private theorem degreePolynomial_quadratic {a : R} (h : (degreePolynomial G a).natDegree ≤ 2) :
    ∃ b ∈ G 0, ∃ c ∈ G 1, ∃ d ∈ G 2, b+c+d = a := by
  refine ⟨_,degreePolynomial_coeff G 0 a,_,degreePolynomial_coeff G 1 a,
    _,degreePolynomial_coeff G 2 a,?_⟩
  have ht : (degreePolynomial G a).natDegree < 3 := Nat.lt_succ_of_le h
  have eq := Polynomial.eval_eq_sum_range' ht (1 : R)
  rw [degreePolynomial_one] at eq
  simpa [Finset.sum_range_succ] using eq.symm

theorem irreducible_cubic_in_graded_prime [IsDomain R] (p : Ideal R) (hp : p.IsPrime)
    (units : ∀ a ∈ G 0, a ≠ 0 → IsUnit a)
    (low : ∀ a ∈ G 0, ∀ b ∈ G 1, ∀ c ∈ G 2, a+b+c ∈ p → a+b+c = 0)
    {q : R} (degree : q ∈ G 3) (nz : q ≠ 0) (mem : q ∈ p) : Irreducible q := by
  classical
  refine ⟨fun u => hp.ne_top (p.eq_top_of_isUnit_mem mem u),?_⟩
  intro a b eq
  have na : a ≠ 0 := fun e => nz (by simp [eq,e])
  have nb : b ≠ 0 := fun e => nz (by simp [eq,e])
  have honest {x : R} (n : x ≠ 0) : degreePolynomial G x ≠ 0 := by
    intro e
    apply n
    rw [← degreePolynomial_one G x, e, Polynomial.eval_zero]
  have sum : (degreePolynomial G a).natDegree + (degreePolynomial G b).natDegree = 3 := by
    rw [← Polynomial.natDegree_mul (honest na) (honest nb), ← map_mul, ← eq,
      degreePolynomial_homogeneous G degree]
    simp [Polynomial.natDegree_monomial,nz]
  by_cases ac : (degreePolynomial G a).natDegree = 0
  · exact Or.inl (units a (degreePolynomial_constant G ac) na)
  by_cases bc : (degreePolynomial G b).natDegree = 0
  · exact Or.inr (units b (degreePolynomial_constant G bc) nb)
  have impossible {x : R} (hx : x ≠ 0) (lin : (degreePolynomial G x).natDegree ≤ 2) (inside : x ∈ p) :
      False := by
    obtain ⟨c,hc,d,hd,f,hf,e⟩ := degreePolynomial_quadratic G lin
    exact hx (e.symm.trans (low c hc d hd f hf (e.symm ▸ inside)))
  rcases hp.mem_or_mem (eq ▸ mem : a*b ∈ p) with ha | hb
  · exact (impossible na (by omega) ha).elim
  · exact (impossible nb (by omega) hb).elim


end Degree

open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

/-- A cubic of least positive degree in the image ideal modulo a
factorial quadric generates a prime ideal in that quotient. -/
theorem cubic_pair_prime {k : Type u} [Field k] {ι : Type v}
    (F : homogeneousSubmodule ι k 2) (T : homogeneousSubmodule ι k 3)
    [IsDomain (MvPolynomial ι k ⧸ Ideal.span {F.val})]
    [UniqueFactorizationMonoid (MvPolynomial ι k ⧸ Ideal.span {F.val})]
    (p : Ideal (MvPolynomial ι k)) [p.IsPrime] (inF : F.val ∈ p) (inT : T.val ∈ p)
    (low : ∀ a ∈ p, a.totalDegree ≤ 2 → a ∈ Ideal.span {F.val}) (outside : T.val ∉ Ideal.span {F.val}) :
    (Ideal.span {F.val,T.val}).IsPrime := by
  classical
  let I : Ideal (MvPolynomial ι k) := Ideal.span {F.val}
  let A := MvPolynomial ι k ⧸ I
  let π := Ideal.Quotient.mk I
  let G := Stacks.GradedQuotient.grading (homogeneousSubmodule ι k) I
  have homogeneous : I.IsHomogeneous (homogeneousSubmodule ι k) := by
    apply Ideal.homogeneous_span
    intro x hx
    have e : x = F.val := Set.mem_singleton_iff.mp hx
    subst x
    exact ⟨2,F.property⟩
  letI : GradedRing G := Stacks.GradedQuotient.gradedRing (homogeneousSubmodule ι k) I homogeneous
  have inc : I ≤ p := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr inF)
  have down : (p.map π).comap π = p := Ideal.comap_map_mk inc
  have prime : (p.map π).IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime inc
  have zeroUnits (a : A) (h : a ∈ G 0) (nz : a ≠ 0) : IsUnit a := by
    obtain ⟨b,hb,rfl⟩ := (Stacks.GradedQuotient.mem_grading _ _).1 h
    have deg : b.totalDegree = 0 :=
      Nat.eq_zero_of_le_zero (MvPolynomial.IsHomogeneous.totalDegree_le hb)
    have eq := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp deg
    have bn : b.coeff 0 ≠ 0 := by
      intro e
      apply nz
      conv_lhs => rw [eq,e,map_zero,map_zero]
    change IsUnit (π b)
    have unit : IsUnit (MvPolynomial.C (b.coeff 0) : MvPolynomial ι k) :=
      (isUnit_iff_ne_zero.mpr bn).map MvPolynomial.C
    exact (congrArg (fun z : MvPolynomial ι k => IsUnit (π z)) eq).mpr (unit.map π)
  have noLow (a : A) (ha : a ∈ G 0) (b : A) (hb : b ∈ G 1)
      (d : A) (hd : d ∈ G 2) (mem : a+b+d ∈ p.map π) : a+b+d = 0 := by
    obtain ⟨c,hc,rfl⟩ := (Stacks.GradedQuotient.mem_grading _ _).1 ha
    obtain ⟨e,he,rfl⟩ := (Stacks.GradedQuotient.mem_grading _ _).1 hb
    obtain ⟨f,hf,rfl⟩ := (Stacks.GradedQuotient.mem_grading _ _).1 hd
    have m : c+e+f ∈ (p.map π).comap π := by
      change π (c+e+f) ∈ p.map π
      simpa only [map_add] using mem
    rw [down] at m
    have de : (c+e).totalDegree ≤ 2 := (MvPolynomial.totalDegree_add c e).trans (max_le
      (le_trans (MvPolynomial.IsHomogeneous.totalDegree_le hc) (by decide : 0 ≤ 2))
      (le_trans (MvPolynomial.IsHomogeneous.totalDegree_le he) (by decide : 1 ≤ 2)))
    have df : (c+e+f).totalDegree ≤ 2 := (MvPolynomial.totalDegree_add _ _).trans
      (max_le de (MvPolynomial.IsHomogeneous.totalDegree_le hf))
    have z : π (c+e+f) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (low _ m df)
    simpa only [map_add] using z
  have nz : π T.val ≠ 0 := fun e => outside (Ideal.Quotient.eq_zero_iff_mem.mp e)
  have member : π T.val ∈ G 3 := (Stacks.GradedQuotient.mem_grading _ _).2 ⟨T.val,T.property,rfl⟩
  have irr := irreducible_cubic_in_graded_prime G (p.map π) prime zeroUnits noLow
    (q := π T.val) member
    nz (Ideal.mem_map_of_mem π inT)
  have qprime : (Ideal.span {π T.val}).IsPrime :=
    (Ideal.span_singleton_prime nz).mpr irr.prime
  let J : Ideal (MvPolynomial ι k) := Ideal.span {F.val,T.val}
  have IinJ : I ≤ J := Ideal.span_le.mpr
    (Set.singleton_subset_iff.mpr (Ideal.subset_span (Set.mem_insert _ _)))
  have eq : J.map π = Ideal.span {π T.val} := by
    change (Ideal.span {F.val, T.val}).map π = _
    have fz : π F.val = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton, fz, Ideal.span_insert_zero]
  have top : ((Ideal.span {π T.val}).comap π) = J := eq ▸ Ideal.comap_map_mk IinJ
  change J.IsPrime
  rw [← top]
  exact qprime.comap π


/-- In codimension two, the quadratic and any independent cubic then
give the entire prime ideal, including in all higher degrees. -/
theorem cubic_ideal {k : Type u} [Field k] {ι : Type v} [Finite ι]
    (F : homogeneousSubmodule ι k 2) (T : homogeneousSubmodule ι k 3)
    [IsDomain (MvPolynomial ι k ⧸ Ideal.span {F.val})]
    [UniqueFactorizationMonoid (MvPolynomial ι k ⧸ Ideal.span {F.val})]
    (p : Ideal (MvPolynomial ι k)) [p.IsPrime] (inF : F.val ∈ p) (inT : T.val ∈ p)
    (low : ∀ a ∈ p, a.totalDegree ≤ 2 → a ∈ Ideal.span {F.val})
    (outside : T.val ∉ Ideal.span {F.val}) (ne : F.val ≠ 0)
    (height : p.height ≤ 2) : p = Ideal.span {F.val,T.val} := by
  classical
  let I : Ideal (MvPolynomial ι k) := Ideal.span {F.val}
  let J : Ideal (MvPolynomial ι k) := Ideal.span {F.val,T.val}
  letI ip : I.IsPrime := (Ideal.Quotient.isDomain_iff_prime I).mp (by unfold I; infer_instance)
  letI jp : J.IsPrime := cubic_pair_prime F T p inF inT low outside
  have one : (⊥ : Ideal (MvPolynomial ι k)) < I := by
    apply lt_of_le_not_ge bot_le
    intro le
    exact ne (le (Ideal.mem_span_singleton_self _))
  have two : I < J := by
    refine lt_of_le_not_ge (Ideal.span_le.mpr
      (Set.singleton_subset_iff.mpr (Ideal.subset_span (Set.mem_insert _ _)))) ?_
    exact fun le => outside (le (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  have jp' : J ≤ p := by
    apply Ideal.span_le.mpr
    intro a ha
    rcases Set.mem_insert_iff.mp ha with rfl | ha
    · exact inF
    · rw [Set.mem_singleton_iff.mp ha]
      exact inT
  refine le_antisymm ?_ jp'
  by_contra bad
  have third : J < p := lt_of_le_not_ge jp' bad
  have step := Ideal.height_add_one_le_of_lt_of_isPrime one
  have a : (1 : ℕ∞) ≤ I.height :=
    (by simpa using add_le_add_right (zero_le (⊥ : Ideal (MvPolynomial ι k)).height) 1 :
      (1 : ℕ∞) ≤ (⊥ : Ideal (MvPolynomial ι k)).height + 1).trans step
  have b : (2 : ℕ∞) ≤ J.height :=
    (show (1 : ℕ∞) + 1 ≤ I.height + 1 from add_le_add a le_rfl).trans
      (Ideal.height_add_one_le_of_lt_of_isPrime two)
  have c : (3 : ℕ∞) ≤ p.height :=
    (show (2 : ℕ∞) + 1 ≤ J.height + 1 from add_le_add b le_rfl).trans
      (Ideal.height_add_one_le_of_lt_of_isPrime third)
  exact (by decide : ¬ (3 : ℕ∞) ≤ 2) (c.trans height)

end FanoThreefolds.PanelE.GenusEightRecognition.Cubic
