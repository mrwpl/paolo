import FanoThreefolds.PanelBProposal
import FanoThreefolds.PanelBPentagonElimination
import StacksFrontier.AlgebraicGeometry.Constructions.ProjDegreeOneRepresents
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeNonvanishingLocus
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.HypersurfaceSmooth

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (degreeSection twistingSheaf)

universe u
namespace FanoThreefolds.PanelB.Pentagon
namespace GlobalSlice
noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra
variable (k : Type u) [Field k]

def coord (i : Fin 4) : polyGrading k 3 1 := ⟨X i, isHomogeneous_X k i⟩

/-- The cyclic Plücker coordinates on the central linear three-space.
The fourth homogeneous coordinate is its separating linear form. -/
def rows : Fin 5 → polyGrading k 3 1 :=
  let a := coord k 0
  let b := coord k 1
  let c := coord k 2
  let t := coord k 3
  ![a,b,c,-(4 • a) - 3 • b - 2 • c - t,3 • a + 2 • b + c + t]

def quadric (i : Fin 5) : polyGrading k 3 2 :=
  ⟨(rows k i).val * (rows k (i+2)).val, (rows k i).property.mul (rows k (i+2)).property⟩

local instance sliceTwistInvertible : Stacks.Ample.IsInvertibleModule
    (AlgebraicGeometry.Proj (polyGrading k 3)) (twistingSheaf (polyGrading k 3) 2) :=
  Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf
    (polyGrading k 3) (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 3) 2

def equationIdeal (i : Fin 5) : (AlgebraicGeometry.Proj (polyGrading k 3)).IdealSheafData :=
  zeroScheme _ (twistingSheaf (polyGrading k 3) (2 : ℤ)) (degreeSection (polyGrading k 3) 2 (quadric k i))

def sliceIdeal : (AlgebraicGeometry.Proj (polyGrading k 3)).IdealSheafData :=
  ⨆ i, equationIdeal k i

private theorem mem_equationIdeal (i : Fin 5) (x : AlgebraicGeometry.Proj (polyGrading k 3)) :
    x ∈ (equationIdeal k i).support ↔ (quadric k i).val ∈ x.asHomogeneousIdeal := by
  let A := polyGrading k 3
  have h : Stacks.Ample.nonvanishingLocus (X := AlgebraicGeometry.Proj A)
      (twistingSheaf A (2:ℤ)) (degreeSection A 2 (quadric k i)) =
        (Proj.basicOpen A (quadric k i).val : Set (AlgebraicGeometry.Proj A)) :=
    Stacks.AlgebraicGeometry.ProjDegreeOneRepresents.nonvanishingLocus_degreeSection_eq_basicOpen
      A (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin 4) k) (d := 1) Nat.one_pos 2 _
  let Y := AlgebraicGeometry.Proj A
  let L : Y.Modules := twistingSheaf A (2:ℤ)
  letI : Stacks.Ample.IsInvertibleModule Y L := sliceTwistInvertible k
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property L :=
    sliceTwistInvertible k
  have u := mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme
    (X := Y) L (degreeSection A 2 (quadric k i)) x
  rw [h] at u
  change ((quadric k i).val ∉ x.asHomogeneousIdeal) ↔ x ∉ (equationIdeal k i).support at u
  classical
  constructor
  · intro h
    by_contra hn
    exact (u.1 hn) h
  · intro h
    by_contra hn
    exact (u.2 hn) h

/-- The five homogeneous equations have no projective point on t=0.
This field calculation will be used with arbitrary point residue fields. -/
theorem excludes_infinity {K : Type*} [Field K] [CharZero K] (a b c t : K)
    (q₀ : a*c=0) (q₁ : b*(-4*a-3*b-2*c-t)=0)
    (q₂ : c*(3*a+2*b+c+t)=0) (q₃ : (-4*a-3*b-2*c-t)*a=0)
    (q₄ : (3*a+2*b+c+t)*b=0) (ht : t=0) : a=0 ∧ b=0 ∧ c=0 := by
  subst t
  simp only [sub_zero,add_zero] at q₁ q₂ q₃ q₄
  by_cases ha : a=0
  · subst a
    by_cases hb : b=0
    · subst b
      have cc : c*c=0 := by simpa using q₂
      exact ⟨rfl,rfl,(mul_eq_zero.mp cc).elim id id⟩
    · have h₃ := (mul_eq_zero.mp q₁).resolve_left hb
      have h₄ := (mul_eq_zero.mp q₄).resolve_right hb
      exfalso
      apply hb
      linear_combination h₃ + 2*h₄
  · have hc := (mul_eq_zero.mp q₀).resolve_left ha
    subst c
    have h₃ := (mul_eq_zero.mp q₃).resolve_right ha
    exfalso
    apply ha
    by_cases hb : b=0
    · subst b
      have e : (-4 : K)*a=0 := by simpa using h₃
      exact (mul_eq_zero.mp e).resolve_left (by norm_num)
    · have h₄ := (mul_eq_zero.mp q₄).resolve_right hb
      linear_combination 2*h₃ + 3*h₄

theorem lastChart_top [CharZero k] :
    subschemeChart (sliceIdeal k).subschemeι (3 : Fin 4) = ⊤ := by
  apply eq_top_iff.mpr
  intro z _
  let x := (sliceIdeal k).subschemeι z
  let P := x.asHomogeneousIdeal.toIdeal
  letI : P.IsPrime := x.isPrime
  let K := P.ResidueField
  let φ := algebraMap (MvPolynomial (Fin 4) k) K
  letI : Algebra k K := (φ.comp MvPolynomial.C).toAlgebra
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have onSlice : x ∈ (sliceIdeal k).support :=
    (Set.ext_iff.mp (Scheme.IdealSheafData.range_subschemeι (sliceIdeal k)) x).mp ⟨z,rfl⟩
  have eqs (i : Fin 5) : φ (quadric k i).val = 0 := by
    apply (Ideal.algebraMap_residueField_eq_zero (I := P)).mpr
    apply (mem_equationIdeal k i x).mp
    exact Scheme.IdealSheafData.support_antitone
      (show equationIdeal k i ≤ sliceIdeal k from le_iSup (equationIdeal k) i) onSlice
  change X (3 : Fin 4) ∉ x.asHomogeneousIdeal
  intro ht
  have t : φ (X 3) = 0 := (Ideal.algebraMap_residueField_eq_zero (I := P)).mpr ht
  have negFour : (-4 : K) * φ (X 0) = -(4 * φ (X 0)) := by ring
  have hz : φ (X 0) = 0 ∧ φ (X 1) = 0 ∧ φ (X 2) = 0 := by
    refine excludes_infinity (φ (X 0)) (φ (X 1)) (φ (X 2)) (φ (X 3)) ?_ ?_ ?_ ?_ ?_ t
    · simpa [quadric,rows,coord,nsmul_eq_mul,Fin.reduceAdd,neg_mul,map_ofNat] using eqs 0
    · rw [negFour]
      simpa [quadric,rows,coord,nsmul_eq_mul,Fin.reduceAdd,neg_mul,map_ofNat] using eqs 1
    · simpa [quadric,rows,coord,nsmul_eq_mul,Fin.reduceAdd,neg_mul,map_ofNat] using eqs 2
    · rw [negFour]
      simpa [quadric,rows,coord,nsmul_eq_mul,Fin.reduceAdd,neg_mul,map_ofNat] using eqs 3
    · simpa [quadric,rows,coord,nsmul_eq_mul,Fin.reduceAdd,neg_mul,map_ofNat] using eqs 4
  have all (j : Fin 4) : φ (X j) = 0 := by fin_cases j <;> first | exact hz.1 | exact hz.2.1 | exact hz.2.2 | exact t
  have cover : TopologicalSpace.IsOpenCover
      (fun j : Fin 4 => Proj.basicOpen (polyGrading k 3) (X j)) := iSup_basicOpen_X_eq_top k 3
  obtain ⟨j,hj⟩ := cover.exists_mem x
  exact hj ((Ideal.algebraMap_residueField_eq_zero (I := P)).mp (all j))

end
end GlobalSlice
end FanoThreefolds.PanelB.Pentagon
