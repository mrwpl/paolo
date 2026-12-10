import FanoThreefolds.LowGenusImagePrimes
import FanoThreefolds.LowGenusQuadricRemainder
import FanoThreefolds.LowGenusEquationCounts
import FanoThreefolds.PanelEGenusFourFamily

open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open ProjectiveSpectrum.Proj (twistingSheaf)

universe u
namespace FanoThreefolds.PanelE.LowGenus

variable {k : Type u} [Field k]

private noncomputable def multiplyQuadric (Q : polyGrading k 5 2) :
    polyGrading k 5 1 →ₗ[k] polyGrading k 5 3 where
  toFun a := ⟨Q.val * a.val,Q.property.mul a.property⟩
  map_add' a b := Subtype.ext (mul_add _ _ _)
  map_smul' r a := Subtype.ext (mul_smul_comm _ _ _)

private theorem cubic_mem_multiples (Q : polyGrading k 5 2) (F : polyGrading k 5 3)
    (hq : Q.val ≠ 0) (hf : F.val ≠ 0) (dvd : Q.val ∣ F.val) :
    F ∈ LinearMap.range (multiplyQuadric Q) := by
  obtain ⟨p,eq⟩ := dvd
  have np : p ≠ 0 := fun z => hf (by rw [eq,z,mul_zero])
  have dg := congrArg MvPolynomial.totalDegree eq
  rw [MvPolynomial.IsHomogeneous.totalDegree F.property hf,totalDegree_mul_of_isDomain hq np,
    MvPolynomial.IsHomogeneous.totalDegree Q.property hq] at dg
  have parts : p = homogeneousComponent 0 p + homogeneousComponent 1 p := by
    simpa only [show p.totalDegree = 1 by omega,Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
      using (sum_homogeneousComponent p).symm
  let a : polyGrading k 5 1 := ⟨homogeneousComponent 1 p, homogeneousComponent_mem 1 p⟩
  refine ⟨a,Subtype.ext ?_⟩
  have t := congrArg (homogeneousComponent 3) (eq.trans (congrArg (Q.val * ·) parts))
  have quadratic : (Q.val * homogeneousComponent 0 p).IsHomogeneous 2 :=
    Q.property.mul (homogeneousComponent_isHomogeneous 0 p)
  have cubic : (Q.val * homogeneousComponent 1 p).IsHomogeneous 3 :=
    Q.property.mul (homogeneousComponent_isHomogeneous 1 p)
  have vanishes : homogeneousComponent 3 (Q.val * homogeneousComponent 0 p) = 0 :=
    (homogeneousComponent_of_mem (m := 3) quadratic).trans (if_neg (by decide : (3 : ℕ) ≠ 2))
  change Q.val * homogeneousComponent 1 p = F.val
  simpa only [mul_add, map_add, vanishes, zero_add, homogeneousComponent_eq_self cubic,
    homogeneousComponent_eq_self F.property] using t.symm

/-- Seven independent cubics cannot all lie in the degree-three part of one
nonzero principal quadric ideal of the polynomial ring in six variables. -/
theorem exists_cubic_not_divisible (Q : polyGrading k 5 2) (hq : Q.val ≠ 0)
    (v : Fin 7 → polyGrading k 5 3) (ind : LinearIndependent k v) : ∃ i, ¬ Q.val ∣ (v i).val := by
  classical
  by_contra! all
  let μ := multiplyQuadric Q
  have span : Submodule.span k (Set.range v) ≤ LinearMap.range μ :=
    Submodule.span_le.mpr (by
      rintro _ ⟨i,rfl⟩
      exact cubic_mem_multiples Q (v i) hq (fun eq => ind.ne_zero i (Subtype.ext eq)) (all i))
  have six : Module.finrank k (polyGrading k 5 1) = 6 := by
    change Module.finrank k (homogeneousSubmodule (Fin 6) k 1) = 6
    rw [finrank_homogeneousSubmodule,Fintype.card_fin]
    decide
  letI : Module.Finite k (polyGrading k 5 1) := Module.finite_of_finrank_pos (by omega)
  have bound := (Submodule.finrank_mono span).trans μ.finrank_range_le
  rw [finrank_span_eq_card ind,Fintype.card_fin,six] at bound
  omega

theorem genusFour_regular_equations [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3) (v : AtVolume s dim 6)
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 5)) (comp : CompletePolarization s j) :
    ∃ (Q : polyGrading k 5 2) (F : polyGrading k 5 3), GenusFour.RegularPair Q F ∧
      GenusFour.pairIdeal Q F ≤ j.ker := by
  obtain ⟨⟨Q,hq,hQ⟩,B,ind,inc⟩ := genusFourEquations s dim v j comp
  obtain ⟨i,nd⟩ := exists_cubic_not_divisible Q hq B ind
  have prime : Prime Q.val := QuadricFactorial.prime_quadratic_of_no_linear_product Q (by
    rintro ⟨a,b,eq⟩
    let η := j (genericPoint X)
    have mem := mem_imagePrime_of_equation j 2 Q hQ (genericPoint X)
    rw [eq] at mem
    rcases η.isPrime.mem_or_mem mem with h | h
    · have zero := linear_zero_of_mem_genericPrime j comp.2.2.1 a h
      exact hq (by simpa only [zero,Submodule.coe_zero,zero_mul] using eq)
    · have zero := linear_zero_of_mem_genericPrime j comp.2.2.1 b h
      exact hq (by simpa only [zero,Submodule.coe_zero,mul_zero] using eq))
  exact ⟨Q,B i,GenusFour.regularPair_of_relPrime Q (B i) hq
    (prime.irreducible.isRelPrime_iff_not_dvd.mpr nd),sup_le hQ (inc i)⟩

end FanoThreefolds.PanelE.LowGenus
