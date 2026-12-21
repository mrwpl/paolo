import FanoThreefolds.NativeSpecialFamilyComparisonPencil
import StacksFrontier.RingTheory.Smooth.JacobianCriterion

open AlgebraicGeometry MvPolynomial TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)

universe u
namespace FanoThreefolds.PanelF.SpecialFamilyComparison.GM
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

variable {k : Type u} [Field k]

def rowMinor {R : Type u} [CommRing R] (A : Forms R) (e : Fin 3 ↪ Fin 11) : R :=
  (Matrix.of fun i j : Fin 3 => (A.L i).val.coeff (Finsupp.single (e j) 1)).det

def rankOpen (A : Forms (LineRing k)) : (parameter k).Opens :=
  ⨆ e : Fin 3 ↪ Fin 11, PrimeSpectrum.basicOpen (rowMinor A e)

private theorem minor_specialize (A : Forms (LineRing k)) (h : LineRing k →+* k)
    (e : Fin 3 ↪ Fin 11) : h (rowMinor A e) = rowMinor (mapForms h A) e := by
  rw [rowMinor,rowMinor,RingHom.map_det]
  congr 1

private theorem off_support (l : polyGrading k 10 1)
    (v : Fin 11 →₀ ℕ) (h : ¬ ∃ j : Fin 11, Finsupp.single j 1 = v) :
    l.val.coeff v = 0 := by
  by_contra hn
  have deg := (show l.val.IsHomogeneous 1 from l.2).degree_eq_sum_deg_support
    (mem_support_iff.mpr hn)
  obtain ⟨j,hj⟩ := (Finsupp.sum_eq_one_iff v).mp deg.symm
  exact h ⟨j,hj.symm⟩

theorem independent_iff (A : Forms k) :
    (∃ e : Fin 3 ↪ Fin 11, rowMinor A e ≠ 0) ↔ LinearIndependent k A.L := by
  classical
  let M : Matrix (Fin 11) (Fin 3) k := fun j i => (A.L i).val.coeff (Finsupp.single j 1)
  constructor
  · rintro ⟨e,hn⟩
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    have zero : Matrix.vecMul c
        (Matrix.of fun i j : Fin 3 => (A.L i).val.coeff (Finsupp.single (e j) 1)) = 0 := by
      funext j
      have v := congrArg (fun p : polyGrading k 10 1 => p.val.coeff (Finsupp.single (e j) 1)) hc
      simp only [Submodule.coe_sum,Submodule.coe_smul,MvPolynomial.coeff_sum,
        MvPolynomial.coeff_smul,smul_eq_mul,ZeroMemClass.coe_zero] at v
      simpa [Matrix.vecMul,dotProduct] using v
    unfold rowMinor at hn
    exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero hn zero)
  · intro h
    have inj : ∀ c : Fin 3 → k, M.mulVec c = 0 → c = 0 := by
      intro c hc
      have van : ∑ i, c i • A.L i = 0 := by
        apply Subtype.ext
        apply MvPolynomial.ext
        intro v
        simp only [Submodule.coe_sum,Submodule.coe_smul,MvPolynomial.coeff_sum,
          MvPolynomial.coeff_smul,smul_eq_mul,ZeroMemClass.coe_zero]
        change _ = (0 : k)
        by_cases hv : ∃ j : Fin 11, Finsupp.single j 1 = v
        · obtain ⟨j,rfl⟩ := hv
          have eqn := congrFun hc j
          simp only [M,Matrix.mulVec,dotProduct,Pi.zero_apply] at eqn
          rw [← eqn]
          exact Finset.sum_congr rfl fun i _ => mul_comm _ _
        · exact Finset.sum_eq_zero fun i _ => by rw [off_support (A.L i) v hv,mul_zero]
      exact funext (Fintype.linearIndependent_iff.mp h c van)
    obtain ⟨g,hg⟩ := (Matrix.toLin' M).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.mpr inj)
    let N := LinearMap.toMatrix' g
    have inv : N * M = 1 := by
      simpa only [N,LinearMap.toMatrix'_comp,LinearMap.toMatrix'_toLin',LinearMap.toMatrix'_id]
        using congrArg LinearMap.toMatrix' hg
    obtain ⟨e,he⟩ := Stacks.Smooth.JacobianCriterion.exists_isUnit_det_submatrix_of_mul_eq_one
      M N inv
    refine ⟨e,?_⟩
    have eqn : (Matrix.of fun i j : Fin 3 => (A.L i).val.coeff (Finsupp.single (e j) 1)) =
        (M.submatrix e id).transpose := by ext i j; rfl
    rw [rowMinor,eqn,Matrix.det_transpose]
    exact he.ne_zero

/-- The two endpoints can use different nonvanishing minors. -/
theorem mem_rankOpen (A : Forms (LineRing k)) (h : LineRing k →+* k) :
    parameterPoint h (IsLocalRing.closedPoint k) ∈ rankOpen A ↔
      LinearIndependent k (mapForms h A).L := by
  refine (Opens.mem_iSup (x := PrimeSpectrum.comap h (IsLocalRing.closedPoint k))
    (s := fun e : Fin 3 ↪ Fin 11 => PrimeSpectrum.basicOpen (rowMinor A e))).trans ?_
  rw [← independent_iff]
  apply exists_congr
  intro e
  rw [← minor_specialize]
  change rowMinor A e ∉ (PrimeSpectrum.comap h (IsLocalRing.closedPoint k)).asIdeal ↔ _
  rw [PrimeSpectrum.comap_asIdeal,Ideal.mem_comap]
  change ¬ h (rowMinor A e) ∈ IsLocalRing.maximalIdeal k ↔ _
  rw [IsLocalRing.mem_maximalIdeal,mem_nonunits_iff,not_not,isUnit_iff_ne_zero]

end
end FanoThreefolds.PanelF.SpecialFamilyComparison.GM
