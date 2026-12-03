import DelPezzo.CastelnuovoSectionKernel
import StacksFrontier.AlgebraicGeometry.Curves.VeryAmpleInvertibleSheaves.SectionRingDegreeTwo

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
open Stacks.TensorPowers (natTensorPow)
open Stacks.GradedSections (sectionRing)
open AlgebraicGeometry.GenusOne (gradingK)

universe u

namespace DelPezzo.WeightedQuartic

noncomputable section

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]

abbrev Forms (k : Type*) [CommRing k] (r n : ℕ) := homogeneousSubmodule (Fin r) k n

/-- The homogeneous expressions of degree n with at most one factor of the chosen quadratic
generator. Degrees zero and one contain only ordinary forms. -/
def normalSpace {r : ℕ} (v : Fin r → A) (z : A) (n : ℕ) : Submodule k A where
  carrier := {a | ∃ (p : Forms k r n) (q : Forms k r (n-2)),
    (n < 2 → q = 0) ∧ a = aeval v (p : MvPolynomial _ k) + z * aeval v (q : MvPolynomial _ k)}
  zero_mem' := ⟨0,0,fun _ => rfl,by simp⟩
  add_mem' := by
    rintro a b ⟨p,q,hq,rfl⟩ ⟨p',q',hq',rfl⟩
    exact ⟨p+p',q+q',fun h => by rw [hq h,hq' h,add_zero],by simp [mul_add]; abel⟩
  smul_mem' := by
    rintro a b ⟨p,q,hq,rfl⟩
    exact ⟨a • p,a • q,fun h => by rw [hq h,smul_zero],by
      simp only [Submodule.coe_smul, map_smul, smul_add, mul_smul_comm]⟩

private theorem eval_mem_normalSpace {r n : ℕ} (v : Fin r → A) (z : A)
    (p : Forms k r n) : aeval v (p : MvPolynomial _ k) ∈ normalSpace (k := k) v z n :=
  ⟨p,0,fun _ => rfl,by simp⟩

private theorem variable_mem_normalSpace {r : ℕ} (v : Fin r → A) (z : A) (i : Fin r) :
    v i ∈ normalSpace (k := k) v z 1 := by
  simpa using eval_mem_normalSpace v z (⟨X i, isHomogeneous_X k i⟩ : Forms k r 1)

private theorem quadratic_mem_normalSpace {r : ℕ} (v : Fin r → A) (z : A) :
    z ∈ normalSpace (k := k) v z 2 := by
  exact ⟨0,⟨1,isHomogeneous_one _ k⟩,by omega,by simp⟩

private theorem mul_linear_mem_normalSpace {r n : ℕ} {v : Fin r → A} {z a b : A}
    (ha : a ∈ normalSpace (k := k) v z 1) (hb : b ∈ normalSpace (k := k) v z n) :
    a*b ∈ normalSpace (k := k) v z (n+1) := by
  obtain ⟨p,q,hq,rfl⟩ := ha
  rw [hq (by decide), Submodule.coe_zero, map_zero, mul_zero, add_zero]
  obtain ⟨b,c,hc,rfl⟩ := hb
  let pb : Forms k r (n+1) := ⟨b.1 * p.1, b.2.mul p.2⟩
  by_cases hn : n < 2
  · rw [hc hn, Submodule.coe_zero, map_zero, mul_zero, add_zero]
    exact ⟨pb,0,fun _ => rfl,by simp [pb,mul_comm]⟩
  · let pc : Forms k r ((n+1)-2) :=
      ⟨c.1 * p.1, by
        have hh := c.2.mul p.2
        rwa [show n-2+1 = n+1-2 by omega] at hh⟩
    exact ⟨pb,pc,by omega,by simp [pb,pc]; ring⟩

/-- For two independent pencils in degree one over an algebraically closed field,
their three quadratic products are linearly independent. This needs only the absence
of zero products of two nonzero homogeneous elements of degree one. -/
theorem independent_square_products [IsAlgClosed k] [CharZero k]
    (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] (b : Module.Basis (Fin 2) k (𝒜 1))
    (hmul : ∀ a b : 𝒜 1, a ≠ 0 → b ≠ 0 → a.1 * b.1 ≠ 0) :
    let x := b 0
    let y := b 1
    LinearIndependent k (![
      (⟨x.1*x.1,SetLike.mul_mem_graded x.2 x.2⟩ : 𝒜 2),
      ⟨x.1*y.1,SetLike.mul_mem_graded x.2 y.2⟩,
      ⟨y.1*y.1,SetLike.mul_mem_graded y.2 y.2⟩]) := by
  dsimp only
  let x := b 0
  let y := b 1
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsum : algebraMap k A (c 0) * x.1^2 + algebraMap k A (c 1) * x.1*y.1 +
      algebraMap k A (c 2) * y.1^2 = 0 := by
    have h := congrArg (fun t : 𝒜 2 => t.1) hc
    simpa [Fin.sum_univ_succ, Algebra.smul_def, pow_two, add_assoc, mul_assoc, x,y] using h
  have coeffs (a d : k) (h : a • x + d • y = 0) : a = 0 ∧ d = 0 := by
    constructor
    · simpa [x,y] using congrArg (fun w => b.repr w 0) h
    · simpa [x,y] using congrArg (fun w => b.repr w 1) h
  by_cases h₂ : c 2 = 0
  · have hprod : x.1 * ((c 0 • x + c 1 • y : 𝒜 1) : A) = 0 := by
      simp only [h₂,map_zero,zero_mul,add_zero] at hsum
      simp only [Submodule.coe_add, Submodule.coe_smul, Algebra.smul_def]
      linear_combination hsum
    have hzero : c 0 • x + c 1 • y = 0 := by
      by_contra hn
      exact hmul x _ (b.ne_zero 0) hn hprod
    obtain ⟨ha,hb⟩ := coeffs _ _ hzero
    intro i
    fin_cases i <;> assumption
  · obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq ((c 1)^2 - 4*(c 0)*(c 2)) (n := 2) (by decide)
    have hn (r : k) : r • x + (2*c 2) • y ≠ 0 := fun hz =>
      mul_ne_zero (by norm_num : (2 : k) ≠ 0) h₂ (coeffs _ _ hz).2
    exfalso
    apply hmul _ _ (hn (c 1 + t)) (hn (c 1 - t))
    simp only [Submodule.coe_add, Submodule.coe_smul, Algebra.smul_def]
    have ht' := congrArg (algebraMap k A) ht
    simp only [map_pow, map_sub,map_mul,map_ofNat] at ht'
    have two : algebraMap k A (2 : k) = 2 := _root_.map_ofNat (algebraMap k A) 2
    simp only [map_add, map_sub, map_mul, two]
    linear_combination 4 * algebraMap k A (c 2) * hsum - x.1^2 * ht'

private theorem mem_of_basis {ι : Type*} [Fintype ι] {V W : Submodule k A}
    (b : Module.Basis ι k V) (hb : ∀ j, (b j : A) ∈ W) (a : V) : (a : A) ∈ W := by
  rw [← b.sum_repr a, Submodule.coe_sum]
  exact W.sum_mem fun j _ => W.smul_mem _ (hb j)

/-- Generation in degrees one and two on the arithmetic genus-one member gives a
two-term polynomial normal form in every degree. In particular the square of the
quadratic generator is an ordinary quartic plus an ordinary quadratic times itself. -/
theorem exists_member_normal_forms [IsAlgClosed k] [CharZero k]
    (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] [Module.Finite k (𝒜 1)]
    (hzero : ∀ a ∈ 𝒜 0, ∃ c : k, a = algebraMap k A c)
    (h₁ : Module.finrank k (𝒜 1) = 2) (h₂ : Module.finrank k (𝒜 2) = 4)
    (hnd : ∀ a b : 𝒜 1, a ≠ 0 → b ≠ 0 → a.1*b.1 ≠ 0)
    (hgen : ∀ m, 2 ≤ m → ∀ a ∈ 𝒜 (m+1),
      a ∈ AddSubmonoid.closure {t | ∃ x ∈ 𝒜 1, ∃ y ∈ 𝒜 m, t = x*y}) :
    ∃ (v : Fin 2 → A) (z : A), (∀ j, v j ∈ 𝒜 1) ∧ z ∈ 𝒜 2 ∧
      ∀ n, 𝒜 n ≤ normalSpace (k := k) v z n := by
  classical
  let b := Module.finBasisOfFinrankEq k (𝒜 1) h₁
  let x := b 0
  let y := b 1
  let q : Fin 3 → 𝒜 2 := ![
    ⟨x.1*x.1, SetLike.mul_mem_graded x.2 x.2⟩, ⟨x.1*y.1,SetLike.mul_mem_graded x.2 y.2⟩,
    ⟨y.1*y.1,SetLike.mul_mem_graded y.2 y.2⟩]
  have hq : LinearIndependent k q := independent_square_products 𝒜 b hnd
  have hproper : Submodule.span k (Set.range q) ≠ ⊤ := by
    intro he
    have dh := finrank_span_eq_card hq
    rw [he, finrank_top, h₂, Fintype.card_fin] at dh
    omega
  obtain ⟨z,hz⟩ := not_forall.mp (fun h => hproper (Submodule.eq_top_iff'.mpr h))
  let c := basisOfLinearIndependentOfCardEqFinrank (hq.finCons hz)
    (show Fintype.card (Fin (3+1)) = Module.finrank k (𝒜 2) by rw [Fintype.card_fin,h₂])
  have hc : (c : Fin 4 → 𝒜 2) = Fin.cons (α := fun _ : Fin 4 => 𝒜 2) z q :=
    coe_basisOfLinearIndependentOfCardEqFinrank _ _
  let v (j : Fin 2) : A := b j
  have degreeOne : 𝒜 1 ≤ normalSpace (k := k) v z.1 1 := by
    intro a ha
    exact mem_of_basis b (fun j => variable_mem_normalSpace v z.1 j) ⟨a,ha⟩
  have degreeTwo : 𝒜 2 ≤ normalSpace (k := k) v z.1 2 := by
    intro a ha
    refine mem_of_basis c (fun j => ?_) ⟨a,ha⟩
    rw [congrFun hc j]
    have hx := degreeOne x.2
    have hy := degreeOne y.2
    fin_cases j
    · exact quadratic_mem_normalSpace v z.1
    · exact mul_linear_mem_normalSpace hx hx
    · exact mul_linear_mem_normalSpace hx hy
    · exact mul_linear_mem_normalSpace hy hy
  refine ⟨v,z.1,fun j => (b j).2,z.2,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 =>
      rintro a ha
      obtain ⟨d,rfl⟩ := hzero a ha
      simpa using eval_mem_normalSpace v z.1 (⟨C d,isHomogeneous_C _ d⟩ : Forms k 2 0)
    | 1 => exact degreeOne
    | 2 => exact degreeTwo
    | m+3 =>
      intro a ha
      have hh : AddSubmonoid.closure {t | ∃ x ∈ 𝒜 1, ∃ y ∈ 𝒜 (m+2), t = x*y} ≤
          (normalSpace (k := k) v z.1 (m+3)).toAddSubmonoid := by
        apply AddSubmonoid.closure_le.mpr
        rintro _ ⟨a,ha,b,hb,rfl⟩
        exact mul_linear_mem_normalSpace (degreeOne ha) (ih (m+2) (by omega) hb)
      exact hh (hgen (m+2) (by omega) a ha)

section Curve

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory Stacks.SectionRingGeometric.schemeBraidedCategory
  Stacks.SectionRingGeometric.schemePreadditive Stacks.SectionRingGeometric.schemeTensorRightAdditive
  Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections.sectionAlgebra

/-- Apply the actual section-ring multiplication theorem to the degree-two bundle on an
integral genus-one curve. This also applies to singular members. -/
theorem curve_section_normal_forms {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {R : Scheme.{u}} [R.Over (Spec (.of k))] [IsIntegral R] [IsProper (R ↘ Spec (.of k))]
    (hdim : topologicalKrullDim R ≤ 1) (L : R.Modules) [Stacks.Ample.IsInvertibleModule R L]
    (hgen : SheafOfModules.IsGeneratedByGlobalSections L)
    (hH : IsZero (cohomologyOverField k (R ↘ Spec (.of k)) L 1))
    (hk : Function.Surjective (Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections.baseRingHom k R))
    (h₁ : Module.finrank k (gradingK L k 1) = 2) (h₂ : Module.finrank k (gradingK L k 2) = 4) :
    ∃ (v : Fin 2 → sectionRing L) (z : sectionRing L), (∀ j, v j ∈ gradingK L k 1) ∧
      z ∈ gradingK L k 2 ∧ ∀ n, gradingK L k n ≤ normalSpace (k := k) v z n := by
  let f := R ↘ Spec (.of k)
  letI : CompactSpace R := QuasiCompact.compactSpace_of_compactSpace f
  letI : Module.Free k (gradingK L k 1) := Module.Free.of_divisionRing k _
  letI : Module.Finite k (gradingK L k 1) := Module.finite_of_finrank_pos (by omega)
  obtain ⟨r,s,hepi⟩ := Stacks.Curves.SectionRingDegreeTwo.exists_epi_evalMap L hgen
  letI := hepi
  apply exists_member_normal_forms (gradingK L k)
    (fun _ ha => AlgebraicGeometry.GenusOne.exists_eq_algebraMap_of_mem_zero L k hk ha)
    h₁ h₂ (fun a b ha hb => GradedRestriction.grade_mul_ne_zero L a b ha hb)
  intro m hm a ha
  apply Stacks.Curves.SectionRingDegreeTwo.mem_closure_mul_of_cohomology L k f s
    (fun M => isZero_cohomologyOverField_of_topologicalKrullDim_le k f M (d := 1)
      (by simpa using hdim) (by decide)) _ m hm a ha
  exact hH.of_iso (cohomologyOverFieldIso k f (MonoidalCategory.leftUnitor L) 1)

end Curve

end

end DelPezzo.WeightedQuartic
