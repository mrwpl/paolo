import FanoThreefolds.PanelBProposal
import StacksFrontier.AlgebraicGeometry.ProjCoherentCohomologyFinite.Basic
import StacksFrontier.AlgebraicGeometry.Constructions.ProjToSpecZero
import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Cover
import Mathlib.RingTheory.GradedAlgebra.Radical
import Mathlib.RingTheory.Nullstellensatz
import FanoThreefolds.PanelBLinearSectionCharts

section
open AlgebraicGeometry CategoryTheory MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds.PanelB

/-- The coefficient-space open where the projective zero locus of a family is empty. -/
noncomputable def projectiveAvoidanceOpen {R : Type u} [CommRing R] {n : ℕ} {ι : Type*}
    (G : ι → MvPolynomial (Fin (n+1)) R) : (Spec (.of R)).Opens :=
  let π := projToSpecCoeff R n
  letI : IsProper π := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff R n
  let Z := ProjectiveSpectrum.zeroLocus (polyGrading R n) (Set.range G)
  ⟨(π '' Z)ᶜ, (π.isClosedMap Z (ProjectiveSpectrum.isClosed_zeroLocus _ _)).isOpen_compl⟩

private theorem mem_projToSpecCoeff_iff {R : Type u} [CommRing R] {n : ℕ}
    (x : AlgebraicGeometry.Proj (polyGrading R n)) (r : R) :
    r ∈ ((projToSpecCoeff R n) x).asIdeal ↔ C r ∈ x.asHomogeneousIdeal := by
  change r ∈ (PrimeSpectrum.comap _ (AlgebraicGeometry.Proj.toSpecZero (polyGrading R n) x)).asIdeal ↔ _
  rw [Stacks.AlgebraicGeometry.ProjToSpecZero.toSpecZero_apply]
  change ((DirectSum.decompose (polyGrading R n) (C r)) 0 : MvPolynomial (Fin (n+1)) R) ∈
      x.asHomogeneousIdeal ↔ _
  rw [DirectSum.decompose_of_mem_same (polyGrading R n)
    ((MvPolynomial.mem_homogeneousSubmodule 0 _).2 (MvPolynomial.isHomogeneous_C _ r))]

/-- The affine cone has no nonzero point over the algebraically closed field iff
the ideal of its equations contains some power of every variable. -/
theorem equations_only_zero_iff_variable_powers {k : Type u} [Field k] [IsAlgClosed k]
    {σ ι : Type*} [Finite σ] (g : ι → MvPolynomial σ k) :
    (∀ t : σ → k, (∀ i, eval t (g i) = 0) → t = 0) ↔
      ∀ j : σ, ∃ m : ℕ, X j ^ m ∈ Ideal.span (Set.range g) := by
  let I := Ideal.span (Set.range g)
  constructor
  · intro h j
    change X j ∈ I.radical
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := k) I]
    apply MvPolynomial.mem_vanishingIdeal_iff.mpr
    intro t ht
    have zero := h t (fun i => ht (g i) (Ideal.subset_span ⟨i, rfl⟩))
    simp only [MvPolynomial.aeval_X, zero, Pi.zero_apply]
  · intro hp t ht
    have le : I ≤ RingHom.ker (eval t) := Ideal.span_le.mpr (by
      rintro _ ⟨i, rfl⟩
      exact RingHom.mem_ker.mpr (ht i))
    funext j
    obtain ⟨m, hm⟩ := hp j
    have hx := RingHom.mem_ker.mp ((RingHom.ker_isPrime (eval t)).mem_of_pow_mem m (le hm))
    simpa using hx

/-- A coefficient point is in the actual open exactly when the specialized
homogeneous equations have no nonzero vector of common zeros. -/
theorem mem_projectiveAvoidanceOpen_iff {R k : Type u} [CommRing R] [Field k]
    [IsAlgClosed k] {n : ℕ} {ι : Type*} (G : ι → MvPolynomial (Fin (n+1)) R)
    (hom : ∀ i, ∃ d, (G i).IsHomogeneous d) (φ : R →+* k) (sectionMap : k →+* R)
    (sectionLaw : ∀ x, φ (sectionMap x) = x) :
    (⟨RingHom.ker φ, RingHom.ker_isPrime _⟩ : PrimeSpectrum R) ∈ projectiveAvoidanceOpen G ↔
      ∀ t : Fin (n+1) → k, (∀ i, eval t (MvPolynomial.map φ (G i)) = 0) → t = 0 := by
  classical
  let q : PrimeSpectrum R := ⟨RingHom.ker φ, RingHom.ker_isPrime _⟩
  let S := MvPolynomial (Fin (n+1)) R
  let g := fun i => MvPolynomial.map φ (G i)
  change q ∉ (projToSpecCoeff R n) '' ProjectiveSpectrum.zeroLocus (polyGrading R n)
      (Set.range G) ↔ _
  constructor
  · intro good t root
    by_contra bad
    have nonzero : ∃ j, t j ≠ 0 := by
      by_contra! hz
      exact bad (funext hz)
    obtain ⟨j, hj⟩ := nonzero
    let ev : S →+* k := (eval t).comp (MvPolynomial.map φ)
    let J := RingHom.ker ev
    let p : AlgebraicGeometry.Proj (polyGrading R n) :=
      ⟨J.homogeneousCore (polyGrading R n), (RingHom.ker_isPrime ev).homogeneousCore, by
        intro h
        have hm : X j ∈ J := (Ideal.toIdeal_homogeneousCore_le _ J)
          (h (HomogeneousIdeal.mem_irrelevant_of_mem _ Nat.one_pos
            (Stacks.AlgebraicGeometry.ProjPolyChart.X_mem_one R n j)))
        exact hj (by simpa [J, ev, RingHom.mem_ker] using hm)⟩
    apply good
    refine ⟨p, ?_, ?_⟩
    · rintro _ ⟨i, rfl⟩
      obtain ⟨d, hd⟩ := hom i
      exact Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨d, hd⟩
        (RingHom.mem_ker.mpr (root i))
    · apply PrimeSpectrum.ext
      ext r
      rw [mem_projToSpecCoeff_iff p r]
      change C r ∈ J.homogeneousCore (polyGrading R n) ↔ φ r = 0
      have evC : ev (C r) = φ r := by
        change eval t (MvPolynomial.map φ (C r)) = φ r
        rw [MvPolynomial.map_C, eval_C]
      constructor
      · intro hr
        have hr' : C r ∈ J := (Ideal.toIdeal_homogeneousCore_le (polyGrading R n) J) hr
        exact evC.symm.trans (RingHom.mem_ker.mp hr')
      · intro hr
        apply Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨0, isHomogeneous_C _ r⟩
        exact RingHom.mem_ker.mpr (evC.trans hr)
  · intro noRoot bad
    obtain ⟨p, vanish, above⟩ := bad
    let P := p.asHomogeneousIdeal.toIdeal
    letI : P.IsPrime := p.isPrime
    let π := Ideal.Quotient.mk P
    have coeff (r : R) : C r ∈ P ↔ φ r = 0 := by
      change C r ∈ p.asHomogeneousIdeal ↔ φ r = 0
      rw [← mem_projToSpecCoeff_iff p r, above]
      exact RingHom.mem_ker
    let lift : MvPolynomial (Fin (n+1)) k →+* S ⧸ P :=
      eval₂Hom ((π.comp C).comp sectionMap) (fun j => π (X j))
    have factor : lift.comp (MvPolynomial.map φ) = π := by
      apply MvPolynomial.ringHom_ext
      · intro r
        change lift (MvPolynomial.map φ (C r)) = π (C r)
        simp only [MvPolynomial.map_C, lift, eval₂Hom_C, RingHom.comp_apply]
        apply Ideal.Quotient.eq.mpr
        rw [← map_sub]
        exact (coeff _).2 (by simp [sectionLaw])
      · intro i
        simp [lift]
    have le : Ideal.span (Set.range g) ≤ RingHom.ker lift := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      apply RingHom.mem_ker.mpr
      exact (DFunLike.congr_fun factor (G i)).trans
        ((Ideal.Quotient.eq_zero_iff_mem).2 (vanish (Set.mem_range_self i)))
    have powers := (equations_only_zero_iff_variable_powers g).1 noRoot
    apply p.not_irrelevant_le
    change (HomogeneousIdeal.irrelevant (polyGrading R n)).toIdeal ≤ P
    apply (Stacks.AlgebraicGeometry.ProjPolyChart.irrelevant_le_span_X R n).trans
    apply Ideal.span_le.mpr
    rintro _ ⟨j, rfl⟩
    obtain ⟨m, hm⟩ := powers j
    have inker := (RingHom.ker_isPrime lift).mem_of_pow_mem m (le hm)
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simpa [lift, π, RingHom.mem_ker] using inker

end FanoThreefolds.PanelB
end

section
open AlgebraicGeometry MvPolynomial

namespace FanoThreefolds.PanelB

universe u

private def fourPfaffians {A : Type*} [CommRing A] (p : Fin 10 → A) : Fin 5 → A :=
  ![p 0*p 7 - p 1*p 5 + p 2*p 4, p 0*p 8 - p 1*p 6 + p 3*p 4,
    p 0*p 9 - p 2*p 6 + p 3*p 5, p 1*p 9 - p 2*p 8 + p 3*p 7,
    p 4*p 9 - p 5*p 8 + p 6*p 7]

private theorem map_fourPfaffians {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (p : Fin 10 → A) (l : Fin 5) :
    φ (fourPfaffians p l) = fourPfaffians (fun j => φ (p j)) l := by
  fin_cases l <;> simp [fourPfaffians]

private theorem eval_pluckerQuadrics_eq {k : Type u} [Field k] (p : Fin 10 → k) (l : Fin 5) :
    eval p (pluckerQuadrics k l).val = fourPfaffians p l := by
  fin_cases l <;> simp [pluckerQuadrics, threeTermQuadric, fourPfaffians]

private abbrev NetRing (k : Type u) [Field k] := MvPolynomial (Fin 3 × Fin 10) k

private noncomputable def universalEntry (k : Type u) [Field k] (j : Fin 10) :
    MvPolynomial (Fin 3) (NetRing k) := ∑ i : Fin 3, C (X (i, j)) * X i

/-- The five quadratic equations in the homogeneous net parameters, with family
coefficients on the full thirty-dimensional affine parameter scheme. -/
noncomputable def universalNetPfaffian (k : Type u) [Field k] :
    Fin 5 → MvPolynomial (Fin 3) (MvPolynomial (Fin 3 × Fin 10) k) :=
  fourPfaffians (universalEntry k)

theorem universalNetPfaffian_homogeneous (k : Type u) [Field k] (l : Fin 5) :
    (universalNetPfaffian k l).IsHomogeneous 2 := by
  have h (j : Fin 10) : (universalEntry k j).IsHomogeneous 1 :=
    MvPolynomial.IsHomogeneous.sum _ _ _ (fun i _ =>
      (isHomogeneous_C (Fin 3) (X (i,j))).mul (isHomogeneous_X _ i))
  have homogeneousTriple (a b c d e f : Fin 10) :
      (universalEntry k a * universalEntry k b - universalEntry k c * universalEntry k d +
       universalEntry k e * universalEntry k f).IsHomogeneous 2 :=
    (((h a).mul (h b)).sub ((h c).mul (h d))).add ((h e).mul (h f))
  fin_cases l <;> apply homogeneousTriple

theorem universalNetPfaffian_specialize {k : Type u} [Field k] (c : Fin 3 × Fin 10 → k)
    (t : Fin 3 → k) (l : Fin 5) :
    eval t (MvPolynomial.map (eval c) (universalNetPfaffian k l)) =
      eval (netCombination c t) (pluckerQuadrics k l).val := by
  let φ := (eval t).comp (MvPolynomial.map (eval c))
  change φ (fourPfaffians (universalEntry k) l) = _
  rw [map_fourPfaffians, eval_pluckerQuadrics_eq]
  apply congrArg (fun p : Fin 10 → k => fourPfaffians p l)
  funext j
  simp [φ, universalEntry, netCombination, mul_comm]

/-- On this actual open in `Spec k[cᵢⱼ]`, each nonzero member of the net
avoids the five quadrics defining the dual Grassmannian. -/
noncomputable def dualAvoidanceOpen (k : Type u) [Field k] : (coefficientSpace k).Opens :=
  projectiveAvoidanceOpen (n := 2) (universalNetPfaffian k)

theorem coefficientPoint_mem_dualAvoidanceOpen_iff {k : Type u} [Field k] [IsAlgClosed k]
    (c : Fin 3 × Fin 10 → k) :
    Set.range (coefficientPoint k c).base ⊆ (dualAvoidanceOpen k : Set (coefficientSpace k)) ↔
      ∀ t : Fin 3 → k, (∀ i, eval (netCombination c t) (pluckerQuadrics k i).val = 0) → t = 0 := by
  let o : PrimeSpectrum k := ⟨⊥, Ideal.isPrime_bot⟩
  let q : PrimeSpectrum (NetRing k) := ⟨RingHom.ker (eval c), RingHom.ker_isPrime _⟩
  have qo : (coefficientPoint k c) o = q := rfl
  have hq := mem_projectiveAvoidanceOpen_iff (n := 2) (universalNetPfaffian k)
    (fun i => ⟨2, universalNetPfaffian_homogeneous k i⟩) (eval c) C (fun z => eval_C ..)
  constructor
  · intro h t ht
    apply hq.1 (h ⟨o,qo⟩) t
    exact fun i => (universalNetPfaffian_specialize c t i).trans (ht i)
  · intro h y hy
    obtain ⟨x, rfl⟩ := hy
    have one : x = o := Subsingleton.elim _ _
    have member : q ∈ dualAvoidanceOpen k := hq.2 (fun t ht =>
      h t (fun i => (universalNetPfaffian_specialize c t i).symm.trans (ht i)))
    change (coefficientPoint k c) x ∈ dualAvoidanceOpen k
    rw [one, qo]
    exact member

theorem exists_coefficientPoint_dualAvoidanceOpen (k : Type u) [Field k] [IsAlgClosed k] :
    ∃ c : Fin 3 × Fin 10 → k, Set.range (coefficientPoint k c).base ⊆
      (dualAvoidanceOpen k : Set (coefficientSpace k)) :=
  ⟨exampleNetCoefficients k, (coefficientPoint_mem_dualAvoidanceOpen_iff _).2
    exampleNet_no_degenerate_combination⟩

end FanoThreefolds.PanelB
end
