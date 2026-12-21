import FanoThreefolds.QuadricsProposal
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.MvPolynomial.Nilpotent
import FanoThreefolds.QuadricsEquations
import StacksFrontier.AlgebraicGeometry.Constructions.ProjDegreeOneRepresents
import StacksFrontier.AlgebraicGeometry.NonvanishingPullback.GlobalSections
import StacksFrontier.AlgebraicGeometry.Variety.Curve.NonpositiveDegreeSection

/-!
# Two independent equations on a nondegenerate integral image

Regularity in the polynomial ring is detected in the homogeneous prime of the actual generic point.
-/

section
open AlgebraicGeometry
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open scoped Pointwise

universe u

namespace FanoThreefolds

/-- Relatively prime quadratic forms, the first nonzero, constitute a
regular sequence. The constant-coefficient map witnesses properness. -/
theorem quadrics_regular_of_relPrime {k : Type u} [Field k]
    (F G : polyGrading k 5 2) (hF : F.val ≠ 0) (cop : IsRelPrime F.val G.val) :
    IsRegularQuadricPair F G := by
  let R := MvPolynomial (Fin 6) k
  let ev : R →+* k := MvPolynomial.constantCoeff
  have zero (T : polyGrading k 5 2) : T.val ∈ RingHom.ker ev := by
    change T.val.coeff 0 = 0
    exact MvPolynomial.IsHomogeneous.coeff_eq_zero T.property (by simp)
  have proper : Ideal.ofList [F.val, G.val] ≤ RingHom.ker ev := by
    rw [Ideal.ofList_cons, Ideal.ofList_singleton, sup_le_iff,
      Ideal.span_singleton_le_iff_mem, Ideal.span_singleton_le_iff_mem]
    exact ⟨zero F, zero G⟩
  have second : IsSMulRegular (QuotSMulTop F.val R) G.val := by
    apply (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mpr
    have span : F.val • (⊤ : Ideal R) = Ideal.span {F.val} := by
      simp [← Submodule.ideal_span_singleton_smul]
    intro a ha
    rw [span, Ideal.mem_span_singleton] at ha ⊢
    exact cop.dvd_of_dvd_mul_left ha
  change RingTheory.Sequence.IsRegular R [F.val,G.val]
  constructor
  · rw [RingTheory.Sequence.isWeaklyRegular_cons_iff,
      RingTheory.Sequence.isWeaklyRegular_singleton_iff]
    exact ⟨fun _ _ h => mul_left_cancel₀ hF h, second⟩
  · rw [Ideal.smul_eq_mul, Ideal.mul_top]
    exact fun e => (RingHom.ker_ne_top ev) (top_unique (e.le.trans proper))

end FanoThreefolds
end

section
open AlgebraicGeometry
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open scoped Pointwise

universe u

namespace FanoThreefolds

variable {k : Type u} [Field k]

private theorem isUnit_of_degree_zero {a : MvPolynomial (Fin 6) k}
    (ha : a ≠ 0) (hd : a.totalDegree = 0) : IsUnit a := by
  have eq := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd
  have nz : a.coeff 0 ≠ 0 := fun h => ha (eq.trans (by simp [h]))
  have hc : IsUnit (MvPolynomial.C (σ := Fin 6) (a.coeff 0)) :=
    (isUnit_iff_ne_zero.mpr nz).map MvPolynomial.C
  rwa [← eq] at hc

/-- Two independent quadrics in a prime ideal with no nonzero polynomial of
total degree at most one form a regular sequence in the polynomial ring. -/
theorem quadrics_regular_of_prime_no_linear
    (p : Ideal (MvPolynomial (Fin 6) k)) (hp : p.IsPrime)
    (linear : ∀ a ∈ p, a.totalDegree ≤ 1 → a = 0)
    (v : Fin 2 → polyGrading k 5 2) (ind : LinearIndependent k v)
    (mem : ∀ i, (v i).val ∈ p) : IsRegularQuadricPair (v 0) (v 1) := by
  classical
  let R := MvPolynomial (Fin 6) k
  let F : R := (v 0).val
  let G : R := (v 1).val
  have nz (i : Fin 2) : (v i).val ≠ 0 :=
    fun e => ind.ne_zero i (Subtype.ext e)
  have deg (i : Fin 2) : (v i).val.totalDegree = 2 :=
    MvPolynomial.IsHomogeneous.totalDegree (v i).property (nz i)
  have fne : F ≠ 0 := nz 0
  have gne : G ≠ 0 := nz 1
  have fd : F.totalDegree = 2 := deg 0
  have gd : G.totalDegree = 2 := deg 1
  have irr : Irreducible F := by
    refine ⟨fun h => ?_, ?_⟩
    · have := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp h).2
      omega
    · intro a b hab
      have ab : a * b ≠ 0 := by rwa [← hab]
      have na := left_ne_zero_of_mul ab
      have nb := right_ne_zero_of_mul ab
      have degrees : a.totalDegree + b.totalDegree = 2 := by
        rw [← MvPolynomial.totalDegree_mul_of_isDomain na nb, ← hab, fd]
      by_cases ua : a.totalDegree = 0
      · exact Or.inl (isUnit_of_degree_zero na ua)
      by_cases ub : b.totalDegree = 0
      · exact Or.inr (isUnit_of_degree_zero nb ub)
      have hmem : a * b ∈ p := by rw [← hab]; exact mem 0
      rcases hp.mem_or_mem hmem with ha | hb
      · exact (na (linear a ha (by omega))).elim
      · exact (nb (linear b hb (by omega))).elim
  have noDvd : ¬ F ∣ G := by
    rintro ⟨a, eq⟩
    have na : a ≠ 0 := fun h => gne (by simp [eq, h])
    have add : G.totalDegree = F.totalDegree + a.totalDegree := by
      rw [eq, MvPolynomial.totalDegree_mul_of_isDomain fne na]
    have ca := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
      (show a.totalDegree = 0 by omega)
    have multiple : v 1 = a.coeff 0 • v 0 := by
      apply Subtype.ext
      change G = a.coeff 0 • F
      rw [MvPolynomial.smul_eq_C_mul, mul_comm]
      exact eq.trans (congrArg (F * ·) ca)
    apply ind.notMem_span_image (s := ({0} : Set (Fin 2))) (x := 1) (by decide)
    rw [Set.image_singleton, multiple]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  exact quadrics_regular_of_relPrime (v 0) (v 1) fne (irr.isRelPrime_iff_not_dvd.mpr noDvd)

end FanoThreefolds
end

section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (degreeSection twistingSheaf)

universe u
attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

namespace FanoThreefolds

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]

/-- Vanishing of a homogeneous equation on an integral scheme is detected by
the homogeneous prime of the image of its generic point. -/
private theorem pullback_eq_zero_iff_mem_generic
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 5)) (n : ℕ)
    (f : polyGrading k 5 (n * 1)) :
    pullbackSectionTop j (twistingSheaf (polyGrading k 5) ((n * 1 : ℕ) : ℤ))
      (degreeSection (polyGrading k 5) (n * 1) f) = 0 ↔
      f.val ∈ (j (genericPoint X)).asHomogeneousIdeal := by
  classical
  let A := polyGrading k 5
  let P := AlgebraicGeometry.Proj A
  let T : P.Modules := twistingSheaf A ((n * 1 : ℕ) : ℤ)
  let M := (Scheme.Modules.pullback j).obj T
  let s : Γ(T, ⊤) := degreeSection A (n * 1) f
  let t := pullbackGlobalSections j T s
  letI : Stacks.Ample.IsInvertibleModule P T :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf A
      (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 5) _
  letI : Stacks.Ample.IsInvertibleModule X M := isInvertible_pullbackObj j T
  letI : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M :=
    Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ inferInstance
  let U := Proj.basicOpen A f.val
  have ambient : Stacks.Ample.nonvanishingLocus T s = (U : Set P) :=
    Stacks.AlgebraicGeometry.ProjDegreeOneRepresents.nonvanishingLocus_degreeSection_eq_basicOpen A
      (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin 6) k) Nat.one_pos n f
  have pre : ((j ⁻¹ᵁ U : X.Opens) : Set X) = Stacks.Ample.nonvanishingLocus M t :=
    (congrArg (fun V : Set P => j.base ⁻¹' V) ambient.symm).trans
      (Stacks.NonvanishingPullback.preimage_nonvanishingLocus_pullbackGlobalSections j T s)
  change pullbackSectionTop j T s = 0 ↔ _
  rw [← pullbackGlobalSections_eq_pullbackSectionTop j T s]
  change t = 0 ↔ _
  constructor
  · intro hz
    by_contra h
    have hy : genericPoint X ∈ Stacks.Ample.nonvanishingLocus M t := by
      rw [← pre]
      exact h
    simpa [hz] using hy
  · intro hmem
    by_contra nz
    have hne := nonempty_nonvanishingLocus_of_ne_zero M t nz
    rw [nonvanishingLocus_sectionsOfTop_eq, ← pre] at hne
    obtain ⟨x, hx⟩ := hne
    have hη : genericPoint X ∈ j ⁻¹ᵁ U :=
      ((genericPoint_spec X).specializes (Set.mem_univ x)).mem_open (j ⁻¹ᵁ U).isOpen hx
    exact hη hmem

/-- For a morphism from an integral scheme with injective restriction on
linear forms, any two independent quadratic equations on its image are a
regular sequence in the ambient polynomial ring. -/
theorem quadrics_regular_of_nondegenerate_image
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 5))
    (linear : Function.Injective (pullbackSectionTop j (twistingSheaf (polyGrading k 5) 1)))
    (v : Fin 2 → polyGrading k 5 2) (ind : LinearIndependent k v)
    (eqs : ∀ i, quadricIdeal k (v i) ≤ j.ker) : IsRegularQuadricPair (v 0) (v 1) := by
  classical
  let η : ProjectiveSpectrum (polyGrading k 5) := j (genericPoint X)
  let I := η.asHomogeneousIdeal.toIdeal
  letI : I.IsPrime := η.isPrime
  refine quadrics_regular_of_prime_no_linear I η.isPrime ?_ v ind (fun i =>
    (pullback_eq_zero_iff_mem_generic j 2 (v i)).mp ((quadricIdeal_le_ker_iff j _).mp (eqs i)))
  intro a ha da
  rw [← MvPolynomial.sum_homogeneousComponent a]
  apply Finset.sum_eq_zero
  intro d hd
  have dc : d ≤ a.totalDegree := by simpa using Finset.mem_range.mp hd
  have mem := MvPolynomial.homogeneousComponent_mem_of_mem η.asHomogeneousIdeal.isHomogeneous ha d
  let c := MvPolynomial.homogeneousComponent d a
  have deg : c.IsHomogeneous d := MvPolynomial.homogeneousComponent_mem d a
  change c = 0
  rcases (show d = 0 ∨ d = 1 by omega) with hd0 | hd1
  · subst d
    by_contra nz
    have eq := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (deg.totalDegree nz)
    have nu : c.coeff 0 ≠ 0 := fun h => nz (eq.trans (by simp [h]))
    apply I.notMem_of_isUnit _ mem
    change IsUnit c
    rw [eq]
    exact (isUnit_iff_ne_zero.mpr nu).map MvPolynomial.C
  · subst d
    let f : polyGrading k 5 1 := ⟨c, deg⟩
    have h := (pullback_eq_zero_iff_mem_generic j 1 f).mpr mem
    have z := linear (h.trans (pullbackSectionTop_zero j (twistingSheaf (polyGrading k 5) 1)).symm)
    by_contra nz
    exact Stacks.ProjectiveSpace.Cohomology.degreeSection_ne_zero k 5 1 f nz z

end FanoThreefolds
end
