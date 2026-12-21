import FanoThreefolds.PanelBProposal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic.LinearCombination
import StacksFrontier.RingTheory.Smooth.JacobianCriterion
import StacksFrontier.RingTheory.Smooth.LocallyStandardSmoothDimension
import Mathlib.RingTheory.Nullstellensatz
import FanoThreefolds.PanelBPluckerFrame
import StacksFrontier.AlgebraicGeometry.Constructions.ProjDegreeOneRepresents
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeNonvanishingLocus
import Mathlib.RingTheory.GradedAlgebra.Radical
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import FanoThreefolds.PanelBPluckerChartIdeal

section
open MvPolynomial

namespace FanoThreefolds.PanelB

universe u

/-- Coefficients of the ordered hyperplanes p03+p12, p04+p13, p14+p23. -/
def exampleNetCoefficients (k : Type u) [Field k] (j : Fin 3 × Fin 10) : k :=
  (![![0,0,1,0,1,0,0,0,0,0],
     ![0,0,0,1,0,1,0,0,0,0],
     ![0,0,0,0,0,0,1,1,0,0]] : Fin 3 → Fin 10 → k) j.1 j.2

/-- The entries of the alternating form determined by a member of the net. -/
def netCombination {k : Type u} [Field k] (c : Fin 3 × Fin 10 → k)
    (t : Fin 3 → k) (j : Fin 10) : k := ∑ i, t i * c (i,j)

theorem exampleNet_combination {k : Type u} [Field k] (t : Fin 3 → k) :
    netCombination (exampleNetCoefficients k) t =
      ![0, 0, t 0, t 1, t 0, t 1, t 2, t 2, 0, 0] := by
  funext j
  fin_cases j <;> simp [netCombination, exampleNetCoefficients, Fin.sum_univ_succ]

/-- Evaluating the five actual homogeneous quadrics on the dual net gives five
specified quadratic forms on the three-dimensional coefficient space. -/
theorem exampleNet_pfaffians {k : Type u} [Field k] (t : Fin 3 → k) :
    (fun i => eval (netCombination (exampleNetCoefficients k) t) (pluckerQuadrics k i).val) =
      ![t 0 ^ 2, t 0 * t 1, t 1 ^ 2 - t 0 * t 2, t 1 * t 2, t 2 ^ 2] := by
  rw [exampleNet_combination]
  funext i
  fin_cases i <;> simp [pluckerQuadrics, threeTermQuadric] <;> ring

theorem exampleNet_no_degenerate_combination {k : Type u} [Field k] (t : Fin 3 → k)
    (zero : ∀ i, eval (netCombination (exampleNetCoefficients k) t)
      (pluckerQuadrics k i).val = 0) : t = 0 := by
  have h := exampleNet_pfaffians t
  have h0 := ((congrFun h 0).symm.trans (zero 0))
  have h2 := ((congrFun h 2).symm.trans (zero 2))
  have h4 := ((congrFun h 4).symm.trans (zero 4))
  change t 0 ^ 2 = 0 at h0
  change t 1 ^ 2 - t 0 * t 2 = 0 at h2
  change t 2 ^ 2 = 0 at h4
  have a : t 0 = 0 := (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).1 h0
  have c : t 2 = 0 := (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).1 h4
  have b : t 1 = 0 := (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).1 (by simpa [a] using h2)
  funext i
  fin_cases i <;> assumption

end FanoThreefolds.PanelB
end

section
open MvPolynomial

namespace FanoThreefolds.PanelB

universe u

/-- Restriction of the ten-coordinate ambient equation to the normalized 01-pivot
chart of the Grassmannian. Variables are p02,p03,p04,p12,p13,p14. -/
def pivot01Value {A : Type*} [CommRing A] (p : Fin 10 → A) (x : Fin 6 → A) : A :=
  p 0 + p 1*x 0 + p 2*x 1 + p 3*x 2 + p 4*x 3 + p 5*x 4 + p 6*x 5 +
    p 7*(x 0*x 4-x 1*x 3) + p 8*(x 0*x 5-x 2*x 3) + p 9*(x 1*x 5-x 2*x 4)

def pivot01Gradient {A : Type*} [CommRing A] (p : Fin 10 → A) (x : Fin 6 → A) : Fin 6 → A :=
  ![p 1+p 7*x 4+p 8*x 5, p 2-p 7*x 3+p 9*x 5, p 3-p 8*x 3-p 9*x 4,
    p 4-p 7*x 1-p 8*x 2, p 5+p 7*x 0-p 9*x 2, p 6+p 8*x 0+p 9*x 1]

noncomputable def pivot01Equation {k : Type u} [Field k] (p : Fin 10 → k) :
    MvPolynomial (Fin 6) k := pivot01Value (fun j => C (p j)) X

theorem pivot01Equation_eval {k : Type u} [Field k] (p : Fin 10 → k) (x : Fin 6 → k) :
    eval x (pivot01Equation p) = pivot01Value p x := by
  simp [pivot01Equation,pivot01Value]

theorem pivot01Equation_eval_pderiv {k : Type u} [Field k] (p : Fin 10 → k) (x : Fin 6 → k)
    (j : Fin 6) : eval x (pderiv j (pivot01Equation p)) = pivot01Gradient p x j := by
  fin_cases j <;> simp [pivot01Equation,pivot01Value,pivot01Gradient,pderiv_mul,pderiv_C,pderiv_X] <;> ring

/-- A critical zero of ONE linear equation on the affine chart yields the five
Pfaffian equations on its *coefficients*. There are no rank or regularity assumptions. -/
theorem pivot01_critical_implies_dual_pfaffians {k : Type u} [Field k]
    (p : Fin 10 → k) (x : Fin 6 → k) (value : pivot01Value p x = 0)
    (critical : pivot01Gradient p x = 0) (l : Fin 5) : eval p (pluckerQuadrics k l).val = 0 := by
  have e1 : p 1 = -p 7*x 4-p 8*x 5 := by
    have h := congrFun critical 0
    change p 1+p 7*x 4+p 8*x 5=0 at h
    linear_combination h
  have e2 : p 2 = p 7*x 3-p 9*x 5 := by
    have h := congrFun critical 1
    change p 2-p 7*x 3+p 9*x 5=0 at h
    linear_combination h
  have e3 : p 3 = p 8*x 3+p 9*x 4 := by
    have h := congrFun critical 2
    change p 3-p 8*x 3-p 9*x 4=0 at h
    linear_combination h
  have e4 : p 4 = p 7*x 1+p 8*x 2 := by
    have h := congrFun critical 3
    change p 4-p 7*x 1-p 8*x 2=0 at h
    linear_combination h
  have e5 : p 5 = -p 7*x 0+p 9*x 2 := by
    have h := congrFun critical 4
    change p 5+p 7*x 0-p 9*x 2=0 at h
    linear_combination h
  have e6 : p 6 = -p 8*x 0-p 9*x 1 := by
    have h := congrFun critical 5
    change p 6+p 8*x 0+p 9*x 1=0 at h
    linear_combination h
  have e0 : p 0 = p 7*(x 0*x 4-x 1*x 3) + p 8*(x 0*x 5-x 2*x 3) +
      p 9*(x 1*x 5-x 2*x 4) := by
    unfold pivot01Value at value
    rw [e1,e2,e3,e4,e5,e6] at value
    linear_combination value
  fin_cases l <;>
    simp [pluckerQuadrics,threeTermQuadric,e0,e1,e2,e3,e4,e5,e6] <;> ring

end FanoThreefolds.PanelB
end

section
open AlgebraicGeometry MvPolynomial

namespace FanoThreefolds.PanelB

universe u

/-- A full Jacobian minor at each ground-field zero gives a smooth complete intersection
in affine six-space of the stated relative dimension. -/
theorem affineFiniteCut_locallyStandardSmooth {k : Type u} [Field k] [IsAlgClosed k] {m : ℕ}
    (v : Fin m → MvPolynomial (Fin 6) k)
    (full : ∀ x : Fin 6 → k, (∀ i, eval x (v i) = 0) →
      ∃ e : Fin m ↪ Fin 6, (Matrix.of (fun a b : Fin m =>
        eval x (pderiv (e a) (v b)))).det ≠ 0) :
    RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension (6-m))
      (algebraMap k (MvPolynomial (Fin 6) k ⧸ Ideal.span (Set.range v))) := by
  classical
  let I := Ideal.span (Set.range v)
  let A := MvPolynomial (Fin 6) k ⧸ I
  let P : Algebra.Presentation k A (Fin 6) (Fin m) := Algebra.Presentation.naive (v := v)
  let E (e : Fin m ↪ Fin 6) := Algebra.PreSubmersivePresentation.mk P e e.injective
  let g := fun e : Fin m ↪ Fin 6 => (E e).jacobian
  have quotientMap (p : MvPolynomial (Fin 6) k) : algebraMap P.Ring A p = Ideal.Quotient.mk I p := by
    rw [Algebra.Generators.algebraMap_apply]
    have h : (aeval P.val : MvPolynomial (Fin 6) k →ₐ[k] A) = Ideal.Quotient.mkₐ k I := by
      apply algHom_ext
      intro i
      simp [P, Algebra.Presentation.naive, Algebra.Generators.naive_val] <;> rfl
    exact DFunLike.congr_fun h p
  have g_eq (e : Fin m ↪ Fin 6) : g e = Ideal.Quotient.mk I
      (Matrix.of (fun a b : Fin m => pderiv (e a) (v b))).det := by
    dsimp only [g]
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, quotientMap]
    congr 2
    ext i j
    rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
    rfl
  refine ⟨Set.range g, ?_, ?_⟩
  · by_contra h
    obtain ⟨m, hm, inc⟩ := Ideal.exists_le_maximal _ h
    letI : m.IsMaximal := hm
    let m' := Ideal.comap (Ideal.Quotient.mk I) m
    have hm' : m'.IsMaximal := Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
    obtain ⟨x, heval⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal k hm'
    have point (p : MvPolynomial (Fin 6) k) : Ideal.Quotient.mk I p ∈ m ↔ eval x p = 0 := by
      change p ∈ m' ↔ _
      rw [heval, MvPolynomial.mem_vanishingIdeal_singleton_iff]
      rfl
    obtain ⟨e, he⟩ := full x (fun i => (point _).1 (by
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))]
      exact m.zero_mem))
    have ht := inc (Ideal.subset_span (Set.mem_range_self e))
    rw [g_eq] at ht
    have zero := (point _).1 ht
    rw [RingHom.map_det] at zero
    exact he zero
  · rintro _ ⟨e,rfl⟩
    let z := g e
    let T := Localization.Away z
    have unit : IsUnit (algebraMap A T z) :=
      IsLocalization.map_units T (⟨z, Submonoid.mem_powers z⟩ : Submonoid.powers z)
    let L := Algebra.PreSubmersivePresentation.localizationAway T z
    have hj : IsUnit (L.comp (E e)).jacobian := by
      rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
        Algebra.PreSubmersivePresentation.localizationAway_jacobian, Algebra.smul_def]
      exact unit.mul unit
    rw [← IsScalarTower.algebraMap_eq k A T, RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
    exact (Algebra.SubmersivePresentation.mk _ hj).isStandardSmoothOfRelativeDimension (by
      simp [Algebra.Presentation.dimension, Nat.card_sum] <;> omega)

/-- For three equations on affine six-space a full-rank Jacobian at all common
ground-field zeros makes the quotient locally standard smooth of relative dimension three.
The rank condition is required only at ground-field points. -/
theorem affineThreeCut_locallyStandardSmooth {k : Type u} [Field k] [IsAlgClosed k]
    (v : Fin 3 → MvPolynomial (Fin 6) k)
    (full : ∀ x : Fin 6 → k, (∀ i, eval x (v i) = 0) →
      ∃ e : Fin 3 ↪ Fin 6, (Matrix.of (fun a b : Fin 3 =>
        eval x (pderiv (e a) (v b)))).det ≠ 0) :
    RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 3)
      (algebraMap k (MvPolynomial (Fin 6) k ⧸ Ideal.span (Set.range v))) :=
  affineFiniteCut_locallyStandardSmooth v full

theorem exists_minor_of_linearIndependent_columns {k : Type u} [Field k] {m : ℕ}
    (M : Matrix (Fin 6) (Fin m) k) (inj : ∀ t : Fin m → k, M.mulVec t = 0 → t = 0) :
    ∃ e : Fin m ↪ Fin 6, (M.submatrix e id).det ≠ 0 := by
  classical
  obtain ⟨g, hg⟩ := (Matrix.toLin' M).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.mpr inj)
  let N := LinearMap.toMatrix' g
  have inv : N * M = 1 := by
    simpa only [N,LinearMap.toMatrix'_comp,LinearMap.toMatrix'_toLin',LinearMap.toMatrix'_id]
      using congrArg LinearMap.toMatrix' hg
  obtain ⟨e, he⟩ := Stacks.Smooth.JacobianCriterion.exists_isUnit_det_submatrix_of_mul_eq_one M N inv
  exact ⟨e, he.ne_zero⟩

/-- The literal three hyperplanes on the normalized pivot chart give a smooth
affine threefold wherever the net has no degenerate member. -/
theorem pivot01_locallyStandardSmooth_of_dual_avoidance {k : Type u} [Field k] [IsAlgClosed k]
    (c : Fin 3 × Fin 10 → k) (good : ∀ t : Fin 3 → k,
      (∀ l, eval (netCombination c t) (pluckerQuadrics k l).val = 0) → t = 0) :
    let f := fun i : Fin 3 => pivot01Equation (fun j => c (i,j))
    RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 3)
      (algebraMap k (MvPolynomial (Fin 6) k ⧸ Ideal.span (Set.range f))) := by
  dsimp only
  apply affineThreeCut_locallyStandardSmooth
  intro x values
  let C (i : Fin 3) := fun j : Fin 10 => c (i,j)
  let M : Matrix (Fin 6) (Fin 3) k := fun a b => pivot01Gradient (C b) x a
  have minor := exists_minor_of_linearIndependent_columns M (by
    intro t rel
    apply good
    apply pivot01_critical_implies_dual_pfaffians _ x
    · have h (i : Fin 3) := (pivot01Equation_eval (C i) x).symm.trans (values i)
      have lin : pivot01Value (netCombination c t) x = ∑ i, t i * pivot01Value (C i) x := by
        simp [pivot01Value,netCombination,C,Fin.sum_univ_succ]
        ring
      simp [lin,h]
    · funext a
      have hz := congrFun rel a
      fin_cases a <;>
        simp [M,C,Matrix.mulVec,dotProduct,netCombination,pivot01Gradient,Fin.sum_univ_succ] at hz ⊢ <;>
        linear_combination hz)
  obtain ⟨e,he⟩ := minor
  refine ⟨e,?_⟩
  have matrixEq : Matrix.of (fun a b : Fin 3 =>
      eval x (pderiv (e a) (pivot01Equation (C b)))) = M.submatrix e id := by
    ext a b
    change eval x (pderiv (e a) (pivot01Equation (C b))) = pivot01Gradient (C b) x (e a)
    exact pivot01Equation_eval_pderiv (C b) x (e a)
  exact (congrArg Matrix.det matrixEq).trans_ne he

end FanoThreefolds.PanelB
end

section
open FanoThreefolds.PanelB.Plucker MvPolynomial

namespace FanoThreefolds.PanelB

universe u

/-- Coordinate change induced on alternating forms by a permutation of the five basis vectors. -/
def permutePairCoordinates {R : Type*} [CommRing R] (e : Equiv.Perm (Fin 5))
    (p : Fin 10 → R) (t : Fin 10) : R := entries p (e (pairs t).val.1) (e (pairs t).val.2)

private theorem entry_skew {R : Type*} [CommRing R] (p : Fin 10 → R) (a b : Fin 5) :
    entries p b a = -entries p a b := by
  fin_cases a <;> fin_cases b <;> simp [entries]

theorem entries_permutePairCoordinates {R : Type*} [CommRing R] (e : Equiv.Perm (Fin 5))
    (p : Fin 10 → R) (a b : Fin 5) :
    entries (permutePairCoordinates e p) a b = entries p (e a) (e b) := by
  have ordered (a b : Fin 5) (h : a < b) :
      entries (permutePairCoordinates e p) a b = entries p (e a) (e b) := by
    obtain ⟨t, ht⟩ := pairsEquiv.surjective (⟨(a,b),h⟩ : Pair)
    have ha := congrArg (fun v : Pair => v.val.1) ht
    have hb := congrArg (fun v : Pair => v.val.2) ht
    change (pairs t).val.1 = a at ha
    change (pairs t).val.2 = b at hb
    rw [← ha, ← hb, entries_pair] <;> rfl
  rcases lt_trichotomy a b with h|h|h
  · exact ordered _ _ h
  · subst b
    rw [entries_self,entries_self]
  · calc
      _ = -entries (permutePairCoordinates e p) b a := entry_skew _ b a
      _ = -entries p (e b) (e a) := congrArg Neg.neg (ordered _ _ h)
      _ = _ := (entry_skew p (e b) (e a)).symm

theorem permutePairCoordinates_inverse {R : Type*} [CommRing R] (e : Equiv.Perm (Fin 5))
    (p : Fin 10 → R) : permutePairCoordinates e.symm (permutePairCoordinates e p) = p := by
  funext t
  change entries (permutePairCoordinates e p) _ _ = _
  simp only [entries_permutePairCoordinates, Equiv.apply_symm_apply, entries_pair]

private theorem entry_minors {k : Type u} [Field k] (M : Matrix (Fin 2) (Fin 5) k) (a b : Fin 5) :
    entries (matrixMinors M) a b = M 0 a*M 1 b - M 0 b*M 1 a := by
  fin_cases a <;> fin_cases b <;> simp [entries,matrixMinors_explicit,pairs] <;> ring

theorem exists_matrixMinors_of_five {k : Type u} [Field k] (p : Fin 10 → k)
    (h : ∀ l, five p l = 0) : ∃ M : Matrix (Fin 2) (Fin 5) k, matrixMinors M = p := by
  classical
  by_cases hz : p = 0
  · refine ⟨0,?_⟩
    funext i
    simp [matrixMinors_explicit,hz]
  obtain ⟨t, ht⟩ : ∃ t, p t ≠ 0 := by
    by_contra! hi
    exact hz (funext hi)
  let N := normalizedMatrix p t
  let M : Matrix (Fin 2) (Fin 5) k := ![fun a => (p t)⁻¹ * N 0 a, N 1]
  refine ⟨M,?_⟩
  funext q
  calc
    matrixMinors M q = (p t)⁻¹ * matrixMinors N q := by
      rw [matrixMinors_explicit M q,matrixMinors_explicit N q]
      change (p t)⁻¹ * N 0 _ * N 1 _ - (p t)⁻¹ * N 0 _ * N 1 _ =
        (p t)⁻¹ * (N 0 _ * N 1 _ - N 0 _ * N 1 _)
      ring
    _ = p q := by rw [show matrixMinors N q = p t * p q from normalized_minor_mul p t q h,
                        ← mul_assoc,inv_mul_cancel₀ ht,one_mul]

theorem five_permutePairCoordinates_iff {k : Type u} [Field k] (e : Equiv.Perm (Fin 5))
    (p : Fin 10 → k) : (∀ i, five (permutePairCoordinates e p) i = 0) ↔ (∀ i, five p i = 0) := by
  have forward (f : Equiv.Perm (Fin 5)) (v : Fin 10 → k) (h : ∀ i, five v i = 0) :
      ∀ i, five (permutePairCoordinates f v) i = 0 := by
    obtain ⟨M, rfl⟩ := exists_matrixMinors_of_five v h
    have reindex : permutePairCoordinates f (matrixMinors M) = matrixMinors (M.submatrix id f) := by
      funext t
      rw [permutePairCoordinates, entry_minors, matrixMinors_explicit] <;> rfl
    rw [reindex]
    exact five_on_minors _
  constructor
  · intro hp
    have back := forward e.symm (permutePairCoordinates e p) hp
    rw [permutePairCoordinates_inverse] at back
    exact back
  · exact forward e p

theorem netCombination_permutePairCoordinates {k : Type u} [Field k] (e : Equiv.Perm (Fin 5))
    (c : Fin 3 × Fin 10 → k) (t : Fin 3 → k) :
    netCombination (fun i => permutePairCoordinates e (fun j => c (i.1,j)) i.2) t =
      permutePairCoordinates e (netCombination c t) := by
  funext q
  let a := e (pairs q).val.1
  let b := e (pairs q).val.2
  change (∑ i, t i * entries (fun j => c (i,j)) a b) = entries (netCombination c t) a b
  generalize a = v
  generalize b = w
  fin_cases v <;> fin_cases w <;> simp [entries,netCombination,Fin.sum_univ_succ] <;> ring

/-- The expected smoothness result applies on the normalized affine presentation for
every ordered choice of pivot, including the induced signs in the five quadrics. -/
theorem permutedPivot_locallyStandardSmooth {k : Type u} [Field k] [IsAlgClosed k]
    (e : Equiv.Perm (Fin 5)) (c : Fin 3 × Fin 10 → k)
    (good : ∀ t : Fin 3 → k, (∀ l, eval (netCombination c t) (pluckerQuadrics k l).val = 0) → t = 0) :
    let f := fun i : Fin 3 => pivot01Equation (permutePairCoordinates e (fun j => c (i,j)))
    RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 3)
      (algebraMap k (MvPolynomial (Fin 6) k ⧸ Ideal.span (Set.range f))) := by
  apply pivot01_locallyStandardSmooth_of_dual_avoidance (fun i => permutePairCoordinates e
    (fun j => c (i.1,j)) i.2)
  intro t ht
  apply good t
  have h := (five_permutePairCoordinates_iff e (netCombination c t)).1 (fun l => by
    rw [← netCombination_permutePairCoordinates, ← aeval_quadric (k := k)]
    exact ht l)
  intro l
  change aeval (netCombination c t) (pluckerQuadrics k l).val = 0
  rw [aeval_quadric]
  exact h l

end FanoThreefolds.PanelB
end

section
open AlgebraicGeometry MvPolynomial TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)

universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds.PanelB

/-- A projective point is on the scheme-theoretic zero locus of the actual
degree-d section exactly when its homogeneous prime contains the polynomial. -/
theorem mem_formIdeal_support_iff {k : Type u} [Field k] (d : ℕ) (F : polyGrading k 9 d)
    (x : AlgebraicGeometry.Proj (polyGrading k 9)) : x ∈ (formIdeal k d F).support ↔ F.val ∈ x.asHomogeneousIdeal := by
  let G := polyGrading k 9
  let P := AlgebraicGeometry.Proj G
  let L := twistingSheaf G (d : ℤ)
  letI inv : Stacks.Ample.IsInvertibleModule P L :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf G
      (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 9) (d : ℤ)
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible P.sheaf.obj P.ringCatSheaf.property L :=
    inv
  let degreeComparison (n : ℕ) : Prop := ∀ f : G n,
    Stacks.Ample.nonvanishingLocus (X := P) (twistingSheaf G (n : ℤ)) (degreeSection G n f) =
      (Proj.basicOpen G f.val : Set P)
  have hprod : degreeComparison (d * 1) :=
    Stacks.AlgebraicGeometry.ProjDegreeOneRepresents.nonvanishingLocus_degreeSection_eq_basicOpen
      G (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin 10) k) (d := 1) Nat.one_pos d
  have h : degreeComparison d := (congrArg degreeComparison (Nat.mul_one d)).mp hprod
  have hv := mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme (X := P) L (degreeSection G d F) x
  rw [h F] at hv
  change (F.val ∉ x.asHomogeneousIdeal) ↔ x ∉ (formIdeal k d F).support at hv
  classical
  constructor
  · intro hin
    by_contra hn
    exact (hv.1 hn) hin
  · intro hin
    by_contra hn
    exact (hv.2 hn) hin

/-- Three hyperplanes always cut the coefficient P³ with coordinates 01,02,03,04
in at least one point. This whole P³ satisfies every Grassmannian equation. -/
theorem exists_linearSection_vector {k : Type u} [Field k] (c : Fin 3 × Fin 10 → k) :
    ∃ p : Fin 10 → k, p ≠ 0 ∧ (∀ i, eval p (pluckerQuadrics k i).val = 0) ∧
      ∀ i, eval p (coefficientLinearForms k c i).val = 0 := by
  let M : Matrix (Fin 3) (Fin 4) k := fun i j => c (i, j.castLE (by decide))
  have dim : Module.finrank k (Fin 3 → k) < Module.finrank k (Fin 4 → k) := by simp
  obtain ⟨v, hv, nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := M.mulVecLin) dim)
  let p : Fin 10 → k := ![v 0,v 1,v 2,v 3,0,0,0,0,0,0]
  refine ⟨p, ?_, ?_, ?_⟩
  · intro h
    apply nv
    funext i
    have h' := congrFun h (i.castLE (by decide : 4 ≤ 10))
    fin_cases i <;> simpa [p] using h'
  · intro i
    fin_cases i <;> simp [p, pluckerQuadrics, threeTermQuadric]
  · intro i
    have hz := congrFun (LinearMap.mem_ker.mp hv) i
    change (∑ a : Fin 4, c (i, a.castLE (by decide : 4 ≤ 10)) * v a) = 0 at hz
    simpa [p,coefficientLinearForms,
      Fin.sum_univ_succ] using hz

/-- The *actual scheme* defined by all eight equations is inhabited for every triple
of linear forms in the coefficient space, over the original field. -/
theorem coefficient_linearSection_nonempty {k : Type u} [Field k] (c : Fin 3 × Fin 10 → k) :
    Nonempty (linearSectionIdeal k (coefficientLinearForms k c)).subscheme := by
  classical
  obtain ⟨p, np, hp, hl⟩ := exists_linearSection_vector c
  obtain ⟨j, hj⟩ : ∃ j, p j ≠ 0 := by
    by_contra! h
    exact np (funext h)
  let J := RingHom.ker (eval p)
  let x : AlgebraicGeometry.Proj (polyGrading k 9) :=
    ⟨J.homogeneousCore (polyGrading k 9), (RingHom.ker_isPrime (eval p)).homogeneousCore, by
      intro le
      have hm : X j ∈ J := (Ideal.toIdeal_homogeneousCore_le _ J)
        (le (HomogeneousIdeal.mem_irrelevant_of_mem _ Nat.one_pos
          (Stacks.AlgebraicGeometry.ProjPolyChart.X_mem_one k 9 j)))
      exact hj (by simpa [J,RingHom.mem_ker] using hm)⟩
  have inForm {d : ℕ} (F : polyGrading k 9 d) (ev : eval p F.val = 0) :
      x ∈ (formIdeal k d F).support :=
    (mem_formIdeal_support_iff d F x).2
      (Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨d,F.property⟩ (RingHom.mem_ker.mpr ev))
  let I := linearSectionIdeal k (coefficientLinearForms k c)
  have hx : x ∈ I.support := by
    dsimp only [I,linearSectionIdeal,pluckerIdeal]
    rw [Scheme.IdealSheafData.support_sup]
    constructor
    · rw [Scheme.IdealSheafData.support_iSup]
      exact Closeds.mem_iInf.mpr fun i => inForm _ (hp i)
    · rw [Scheme.IdealSheafData.support_iSup]
      exact Closeds.mem_iInf.mpr fun i => inForm _ (hl i)
  obtain ⟨z, _⟩ := (I.range_subschemeι.symm ▸ hx : x ∈ Set.range I.subschemeι)
  exact ⟨z⟩

end FanoThreefolds.PanelB
end

section
open AlgebraicGeometry CategoryTheory MvPolynomial
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)

universe u
namespace FanoThreefolds.PanelB
open Plucker
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Every free entry of the normalized matrix is a signed two-column minor. -/
theorem sectionChartMap_surjective (k : Type u) [Field k] (t : Fin 10) :
    Function.Surjective (chartMap k t) := by
  classical
  have minor (j : Fin 10) : chartMap k t (dehomCoeff k t (X j)) = matrixMinors (universal k t) j := by
    simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X] using
      DFunLike.congr_fun (chartMap_dehom k t) (X j)
  have variable_preimage (a : Variables.{u} t) : ∃ b, chartMap k t b = X a := by
    obtain ⟨⟨⟨j, hj⟩,i⟩⟩ := a
    let col := (plus t).setValue i j
    obtain ⟨v, hv⟩ := signedColumnEquiv.surjective col
    cases v with
    | inl v =>
      have h : plus v = col := hv
      refine ⟨dehomCoeff k t (X v), (minor v).trans ?_⟩
      change Grassmannian.plucker (universal k t) (plus v) = _
      rw [h]
      exact Grassmannian.plucker_chartMatrix_setValue (k := 3) (n := 5) (plus t)
        (X : Variables.{u} t → MvPolynomial (Variables.{u} t) k) hj i
    | inr v =>
      have h : minus v = col := hv
      refine ⟨-dehomCoeff k t (X v), ?_⟩
      rw [map_neg,minor]
      change -Grassmannian.plucker (universal k t) (plus v) = _
      rw [← minus_minor,h]
      exact Grassmannian.plucker_chartMatrix_setValue (k := 3) (n := 5) (plus t)
        (X : Variables.{u} t → MvPolynomial (Variables.{u} t) k) hj i
  intro p
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨C a, (chartMap k t).commutes a⟩
  | add p q hp hq =>
    obtain ⟨v,rfl⟩ := hp
    obtain ⟨w,rfl⟩ := hq
    exact ⟨v+w,map_add _ _ _⟩
  | mul_X p i hp =>
    obtain ⟨v,rfl⟩ := hp
    obtain ⟨w,hw⟩ := variable_preimage i
    exact ⟨v*w, by rw [map_mul,hw]⟩

theorem sectionChart_kernel {k : Type u} [Field k] (L : Fin 3 → polyGrading k 9 1) (t : Fin 10) :
    RingHom.ker (chartPresentation (linearSectionIdeal k L).subschemeι t) =
      RingHom.ker (chartMap k t).toRingHom ⊔
        Ideal.span (Set.range fun i => dehomCoeff k t (L i).val) := by
  let d : Fin 5 ⊕ Fin 3 → ℕ := Sum.elim (fun _ => 2) (fun _ => 1)
  let F : ∀ i, polyGrading k 9 (d i) := fun i => match i with
    | .inl a => pluckerQuadrics k a
    | .inr b => L b
  have hD : (⨆ i, formIdeal k (d i) (F i)) = linearSectionIdeal k L := by
    rw [iSup_sum] <;> rfl
  rw [chartMap_kernel,plucker_chartKernel,← hD,forms_chartKernel]
  simp only [Ideal.span_range_eq_iSup,iSup_sum] <;> rfl

noncomputable def nativeSectionEquations {k : Type u} [Field k]
    (L : Fin 3 → polyGrading k 9 1) (t : Fin 10) (i : Fin 3) :
    MvPolynomial (Variables.{u} t) k := chartMap k t (dehomCoeff k t (L i).val)

abbrev NativeSectionRing {k : Type u} [Field k]
    (L : Fin 3 → polyGrading k 9 1) (t : Fin 10) :=
  MvPolynomial (Variables.{u} t) k ⧸ Ideal.span (Set.range (nativeSectionEquations L t))

noncomputable def nativeSectionMap {k : Type u} [Field k] (L : Fin 3 → polyGrading k 9 1)
    (t : Fin 10) : MvPolynomial (Fin 9) k →+* NativeSectionRing L t :=
  (Ideal.Quotient.mk _).comp (chartMap k t).toRingHom

theorem nativeSectionMap_surjective {k : Type u} [Field k] (L : Fin 3 → polyGrading k 9 1)
    (t : Fin 10) : Function.Surjective (nativeSectionMap L t) :=
  Ideal.Quotient.mk_surjective.comp (sectionChartMap_surjective k t)

theorem nativeSectionMap_kernel {k : Type u} [Field k] (L : Fin 3 → polyGrading k 9 1)
    (t : Fin 10) : RingHom.ker (nativeSectionMap L t) =
    RingHom.ker (chartPresentation (linearSectionIdeal k L).subschemeι t) := by
  let J := Ideal.span (Set.range fun i => dehomCoeff k t (L i).val)
  have mapJ : J.map (chartMap k t).toRingHom =
      Ideal.span (Set.range (nativeSectionEquations L t)) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  rw [nativeSectionMap,← RingHom.comap_ker,Ideal.mk_ker,← mapJ,
    Ideal.comap_map_of_surjective' (chartMap k t).toRingHom (sectionChartMap_surjective k t) J,
    sectionChart_kernel,sup_comm]

/-- The actual projective affine-open section ring, over the original field, is the
six-variable quotient by the three restrictions, including its full scheme structure. -/
noncomputable def nativeSectionChartEquiv {k : Type u} [Field k]
    (L : Fin 3 → polyGrading k 9 1) (t : Fin 10) :
    NativeSectionRing L t ≃+* Γ((linearSectionIdeal k L).subscheme,
      subschemeChart (linearSectionIdeal k L).subschemeι t) :=
  ((RingHom.quotientKerEquivOfSurjective (nativeSectionMap_surjective L t)).symm.trans
    (Ideal.quotEquivOfEq (nativeSectionMap_kernel L t))).trans
      (RingHom.quotientKerEquivOfSurjective (chartPresentation_surjective _ t))

theorem nativeSectionChartEquiv_apply {k : Type u} [Field k] (L : Fin 3 → polyGrading k 9 1)
    (t : Fin 10) (v : MvPolynomial (Fin 9) k) :
    nativeSectionChartEquiv L t (nativeSectionMap L t v) =
      chartPresentation (linearSectionIdeal k L).subschemeι t v := by
  simp [nativeSectionChartEquiv]

theorem nativeSectionChartEquiv_algebraMap {k : Type u} [Field k]
    (L : Fin 3 → polyGrading k 9 1) (t : Fin 10) (a : k) :
    nativeSectionChartEquiv L t (algebraMap k _ a) =
      chartPresentation (linearSectionIdeal k L).subschemeι t (C a) := by
  have h : nativeSectionMap L t (C a) = algebraMap k _ a := by
    change Ideal.Quotient.mk _ (chartMap k t (C a)) = _
    rw [show chartMap k t (C a) = C a from (chartMap k t).commutes a]
    rfl
  exact h ▸ nativeSectionChartEquiv_apply L t (C a)

end FanoThreefolds.PanelB
end

section
open AlgebraicGeometry MvPolynomial
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)

universe u
namespace FanoThreefolds.PanelB
open Plucker

private def pivotOrder : Fin 10 → Fin 5 → Fin 5 :=
  ![![0,1,2,3,4],![0,2,1,3,4],![0,3,1,2,4],![0,4,1,2,3],![1,2,0,3,4],
    ![1,3,0,2,4],![1,4,0,2,3],![2,3,0,1,4],![2,4,0,1,3],![3,4,0,1,2]]
private def pivotInverse : Fin 10 → Fin 5 → Fin 5 :=
  ![![0,1,2,3,4],![0,2,1,3,4],![0,2,3,1,4],![0,2,3,4,1],![2,0,1,3,4],
    ![2,0,3,1,4],![2,0,3,4,1],![2,3,0,1,4],![2,3,0,4,1],![2,3,4,0,1]]

def pivotPermutation (t : Fin 10) : Equiv.Perm (Fin 5) where
  toFun := pivotOrder t
  invFun := pivotInverse t
  left_inv := by fin_cases t <;> decide
  right_inv := by fin_cases t <;> decide

theorem pivotPermutation_zero (t : Fin 10) : pivotPermutation t 0 = plus t 0 := by
  fin_cases t <;> rfl
theorem pivotPermutation_one (t : Fin 10) : pivotPermutation t 1 = plus t 1 := by
  fin_cases t <;> rfl

theorem pivotPermutation_coordinate {R : Type*} [CommRing R] (t : Fin 10) (p : Fin 10 → R) :
    permutePairCoordinates (pivotPermutation t) p 0 = p t := by
  change entries p (pivotPermutation t 0) (pivotPermutation t 1) = _
  rw [pivotPermutation_zero,pivotPermutation_one]
  exact entries_pair p t

theorem pivotPermutation_formPair {R : Type*} [CommRing R] (t : Fin 10) (a p : Fin 10 → R) :
    (∑ b, permutePairCoordinates (pivotPermutation t) a b *
      permutePairCoordinates (pivotPermutation t) p b) = ∑ j, a j * p j := by
  fin_cases t <;> simp [permutePairCoordinates,pivotPermutation,pivotOrder,entries,pairs,Fin.sum_univ_succ] <;> ring

private def standardMatrix {R : Type*} [CommRing R] (x : Fin 6 → R) : Matrix (Fin 2) (Fin 5) R :=
  ![![1,0,-x 3,-x 4,-x 5], ![0,1,x 0,x 1,x 2]]

private noncomputable def toSix (k : Type u) [Field k] (t : Fin 10) :
    MvPolynomial (Variables.{u} t) k →ₐ[k] MvPolynomial (Fin 6) k :=
  aeval fun a => standardMatrix X a.down.2 ((pivotPermutation t).symm a.down.1.val)

private noncomputable def fromSix (k : Type u) [Field k] (t : Fin 10) :
    MvPolynomial (Fin 6) k →ₐ[k] MvPolynomial (Variables.{u} t) k :=
  let M := universal k t
  let e := pivotPermutation t
  aeval ![M 1 (e 2),M 1 (e 3),M 1 (e 4),-M 0 (e 2),-M 0 (e 3),-M 0 (e 4)]

private theorem toSix_entry {k : Type u} [Field k] (t : Fin 10) (i : Fin 2) (j : Fin 5) :
    toSix k t (universal k t i (pivotPermutation t j)) = standardMatrix X i j := by
  by_cases h0 : j = 0
  · subst j
    rw [pivotPermutation_zero,universal,Grassmannian.chartMatrix_apply_self]
    fin_cases i <;> simp [standardMatrix]
  by_cases h1 : j = 1
  · subst j
    rw [pivotPermutation_one,universal,Grassmannian.chartMatrix_apply_self]
    fin_cases i <;> simp [standardMatrix]
  have free : pivotPermutation t j ∉ Set.range (plus t) := by
    rintro ⟨a,ha⟩
    fin_cases a
    · exact h0 ((pivotPermutation t).injective ((pivotPermutation_zero t).trans ha)).symm
    · exact h1 ((pivotPermutation t).injective ((pivotPermutation_one t).trans ha)).symm
  rw [universal,Grassmannian.chartMatrix_apply_of_notMem _ _ _ free]
  simp [toSix]

private theorem fromSix_entry {k : Type u} [Field k] (t : Fin 10) (i : Fin 2) (j : Fin 5) :
    fromSix k t (standardMatrix X i j) = universal k t i (pivotPermutation t j) := by
  by_cases h0 : j = 0
  · subst j
    rw [pivotPermutation_zero,universal,Grassmannian.chartMatrix_apply_self]
    fin_cases i <;> simp [standardMatrix]
  by_cases h1 : j = 1
  · subst j
    rw [pivotPermutation_one,universal,Grassmannian.chartMatrix_apply_self]
    fin_cases i <;> simp [standardMatrix]
  fin_cases i <;> fin_cases j <;> simp_all [standardMatrix,fromSix]

/-- The native Grassmannian chart and our coordinate order differ by a signed permutation
of their six independent affine coordinates. -/
noncomputable def sixVariableEquiv (k : Type u) [Field k] (t : Fin 10) :
    MvPolynomial (Variables.{u} t) k ≃ₐ[k] MvPolynomial (Fin 6) k :=
  AlgEquiv.ofAlgHom (toSix k t) (fromSix k t)
    (by apply MvPolynomial.algHom_ext
        intro i
        fin_cases i <;> simp [fromSix,toSix_entry,standardMatrix])
    (by apply MvPolynomial.algHom_ext
        rintro ⟨⟨⟨j,hj⟩,i⟩⟩
        change fromSix k t (toSix k t (X _)) = X (⟨(⟨j,hj⟩,i)⟩ : Variables.{u} t)
        simp only [toSix,aeval_X]
        rw [fromSix_entry,Equiv.apply_symm_apply,universal,
          Grassmannian.chartMatrix_apply_of_notMem _ _ _ hj])

private theorem toSix_minor {k : Type u} [Field k] (t v : Fin 10) :
    sixVariableEquiv k t (matrixMinors (universal k t) v) =
      let a := (pivotPermutation t).symm (pairs v).val.1
      let b := (pivotPermutation t).symm (pairs v).val.2
      standardMatrix X 0 a * standardMatrix X 1 b - standardMatrix X 0 b * standardMatrix X 1 a := by
  have mapped (i : Fin 2) (j : Fin 5) : toSix k t (universal k t i j) =
      standardMatrix X i ((pivotPermutation t).symm j) := by
    simpa using toSix_entry (k := k) t i ((pivotPermutation t).symm j)
  change toSix k t _ = _
  simp [matrixMinors_explicit,mapped]

/-- The six free entries, in the signed order of the normalized frame, form polynomial
coordinates on each genuine pivot chart. -/
def chartFreeIndex (i : Fin 6) : Fin 10 := (Fin.castLE (by decide : 6 ≤ 9) i).succ

set_option maxHeartbeats 600000 in
theorem sixVariableEquiv_normalizedMinor {k : Type u} [Field k] (t : Fin 10) (i : Fin 6) :
    sixVariableEquiv k t
      (permutePairCoordinates (pivotPermutation t) (matrixMinors (universal k t)) (chartFreeIndex i)) =
        X i := by
  fin_cases t <;> fin_cases i <;>
    simp [chartFreeIndex,permutePairCoordinates,pivotPermutation,pivotOrder,pivotInverse,
      pairs,entries,toSix_minor,standardMatrix] <;> ring

set_option maxHeartbeats 1000000 in
theorem sixVariableEquiv_equation {k : Type u} [Field k] (c : Fin 3 × Fin 10 → k)
    (t : Fin 10) (i : Fin 3) :
    sixVariableEquiv k t (nativeSectionEquations (coefficientLinearForms k c) t i) =
      pivot01Equation (permutePairCoordinates (pivotPermutation t) (fun j => c (i,j))) := by
  have restrict : nativeSectionEquations (coefficientLinearForms k c) t i =
      ∑ j, C (c (i,j)) * matrixMinors (universal k t) j := by
    change ((chartMap k t).toRingHom.comp (dehomCoeff k t)) _ = _
    rw [chartMap_dehom]
    simp [coefficientLinearForms]
  rw [restrict,map_sum]
  simp only [map_mul,toSix_minor,show ∀ a : k, sixVariableEquiv k t (C a) = C a from
    (sixVariableEquiv k t).commutes]
  fin_cases t <;>
    simp [pivot01Equation,pivot01Value,standardMatrix,permutePairCoordinates,pivotPermutation,
      pivotOrder,pivotInverse,entries,pairs,Fin.sum_univ_succ] <;> ring

noncomputable def sixVariableQuotientEquiv {k : Type u} [Field k]
    (c : Fin 3 × Fin 10 → k) (t : Fin 10) :
    NativeSectionRing (coefficientLinearForms k c) t ≃ₐ[k]
      MvPolynomial (Fin 6) k ⧸ Ideal.span (Set.range fun i : Fin 3 =>
        pivot01Equation (permutePairCoordinates (pivotPermutation t) (fun j => c (i,j)))) :=
  Ideal.quotientEquivAlg _ _ (sixVariableEquiv k t) (by
    rw [Ideal.map_span,← Set.range_comp]
    congr 2
    funext i
    exact (sixVariableEquiv_equation c t i).symm)

end FanoThreefolds.PanelB
end

section
open AlgebraicGeometry CategoryTheory MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.ProjectiveChart

universe u
namespace FanoThreefolds.PanelB

noncomputable abbrev SixSectionRing {k : Type u} [Field k]
    (c : Fin 3 × Fin 10 → k) (j : Fin 10) :=
  MvPolynomial (Fin 6) k ⧸ Ideal.span (Set.range fun i : Fin 3 =>
    pivot01Equation (permutePairCoordinates (pivotPermutation j) (fun b => c (i,b))))

noncomputable def sixSectionChartEquiv {k : Type u} [Field k] (c : Fin 3 × Fin 10 → k)
    (j : Fin 10) :
    SixSectionRing c j ≃+* Γ((linearSectionIdeal k (coefficientLinearForms k c)).subscheme,
      subschemeChart (linearSectionIdeal k (coefficientLinearForms k c)).subschemeι j) :=
  (sixVariableQuotientEquiv c j).symm.toRingEquiv.trans
    (nativeSectionChartEquiv (coefficientLinearForms k c) j)

theorem sixSectionChartEquiv_algebraMap {k : Type u} [Field k] (c : Fin 3 × Fin 10 → k)
    (j : Fin 10) (a : k) : sixSectionChartEquiv c j (algebraMap k _ a) =
      chartPresentation (linearSectionIdeal k (coefficientLinearForms k c)).subschemeι j (C a) := by
  change nativeSectionChartEquiv _ j ((sixVariableQuotientEquiv c j).symm (algebraMap k _ a)) = _
  rw [AlgEquiv.commutes,nativeSectionChartEquiv_algebraMap]

/-- Smoothness is glued on all the genuine affine projective charts of the supplied three cuts. -/
theorem linearSection_smoothOfRelativeDimension_of_charts_at {k : Type u} [Field k] (d : ℕ)
    (c : Fin 3 × Fin 10 → k)
    (smoothCharts : ∀ j, RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension d)
      (algebraMap k (SixSectionRing c j))) :
    SmoothOfRelativeDimension d
      ((linearSectionIdeal k (coefficientLinearForms k c)).subschemeι ≫ projToSpecCoeff k 9) := by
  let j₀ := (linearSectionIdeal k (coefficientLinearForms k c)).subschemeι
  let iso := RingHom.locally_respectsIso (RingHom.isStandardSmoothOfRelativeDimension_respectsIso
    (n := d))
  refine HasRingHomProperty.of_iSup_eq_top (P := @SmoothOfRelativeDimension d)
    (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension d))
    (fun j : Fin 10 => ⟨subschemeChart j₀ j,isAffineOpen_subschemeChart j₀ j⟩)
    (iSup_subschemeChart_eq_top j₀) fun j => ?_
  let ψ := ((j₀ ≫ projToSpecCoeff k 9).appLE ⊤ (subschemeChart j₀ j) le_top).hom
  let e : k ≃+* Γ(Spec (.of k),⊤) := (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv
  have comp : ψ.comp e.toRingHom =
      (sixSectionChartEquiv c j).toRingHom.comp (algebraMap k (SixSectionRing c j)) := by
    ext a
    exact (chartPresentation_C j₀ j a).symm.trans (sixSectionChartEquiv_algebraMap c j a).symm
  have h := iso.1 _ (sixSectionChartEquiv c j) (smoothCharts j)
  rw [← comp] at h
  have r := iso.2 _ e.symm h
  rwa [RingHom.comp_assoc,show e.toRingHom.comp e.symm.toRingHom = RingHom.id _ from
    RingHom.ext e.apply_symm_apply,RingHom.comp_id] at r

theorem linearSection_smoothOfRelativeDimension_of_charts {k : Type u} [Field k]
    (c : Fin 3 × Fin 10 → k)
    (smoothCharts : ∀ j, RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 3)
      (algebraMap k (SixSectionRing c j))) :
    SmoothOfRelativeDimension 3
      ((linearSectionIdeal k (coefficientLinearForms k c)).subschemeι ≫ projToSpecCoeff k 9) :=
  linearSection_smoothOfRelativeDimension_of_charts_at 3 c smoothCharts

theorem linearIndependent_coefficientForms_of_dual_avoidance {k : Type u} [Field k]
    (c : Fin 3 × Fin 10 → k) (good : ∀ t : Fin 3 → k, (∀ l, eval (netCombination c t)
      (pluckerQuadrics k l).val = 0) → t = 0) : LinearIndependent k (coefficientLinearForms k c) := by
  classical
  refine Fintype.linearIndependent_iff.mpr fun t rel i => congrFun (good t ?_) i
  have coeff (j : Fin 10) : netCombination c t j = 0 := by
    let x : Fin 10 → k := fun b => if j = b then 1 else 0
    have h := congrArg (fun v : polyGrading k 9 1 => eval x v.val) rel
    simpa [netCombination,coefficientLinearForms,x,Finset.mul_sum,
      Submodule.coe_sum,Algebra.smul_def] using h
  have zero : netCombination c t = 0 := funext coeff
  intro l
  rw [zero]
  fin_cases l <;> simp [pluckerQuadrics,threeTermQuadric]

theorem smoothExpectedSection_of_dual_avoidance {k : Type u} [Field k] [IsAlgClosed k]
    (c : Fin 3 × Fin 10 → k) (good : ∀ t : Fin 3 → k, (∀ l, eval (netCombination c t)
      (pluckerQuadrics k l).val = 0) → t = 0) : IsSmoothExpectedSection k c := by
  let D := linearSectionIdeal k (coefficientLinearForms k c)
  letI : Nonempty D.subscheme := coefficient_linearSection_nonempty c
  letI : SmoothOfRelativeDimension 3 (D.subschemeι ≫ projToSpecCoeff k 9) :=
    linearSection_smoothOfRelativeDimension_of_charts c
      (fun t => permutedPivot_locallyStandardSmooth (pivotPermutation t) c good)
  exact ⟨linearIndependent_coefficientForms_of_dual_avoidance c good,
    SmoothOfRelativeDimension.smooth (n := 3) (D.subschemeι ≫ projToSpecCoeff k 9),
    topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field 3
      (D.subschemeι ≫ projToSpecCoeff k 9)⟩

theorem exampleNet_smoothExpectedSection (k : Type u) [Field k] [IsAlgClosed k] :
    IsSmoothExpectedSection k (exampleNetCoefficients k) :=
  smoothExpectedSection_of_dual_avoidance _ exampleNet_no_degenerate_combination

end FanoThreefolds.PanelB
end
