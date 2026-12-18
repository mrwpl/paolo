import FanoThreefolds.NativeConnectedFamiliesSections
import FanoThreefolds.NativeConnectedFamiliesMovingCut
import FanoThreefolds.PanelBSuppliedGrassmannianSection
import FanoThreefolds.PanelBLinearSectionCharts
import FanoThreefolds.NativeGenusTenConstructionProof

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelF.API20261208
universe u
namespace FanoThreefolds.PanelF.ConnectedFamilies
attribute [local instance] MvPolynomial.gradedAlgebra
open MvPolynomial Stacks.ProjectiveChart
open FanoThreefolds.PanelF.SpecialFamilyComparison (Presented)
namespace Linear
open MovingCut (specPoint Forms Quadrics liftQuadrics project relations fixed_kernel)
noncomputable section
variable {m n : ℕ}

abbrev Coeff (k : Type u) [CommRing k] (m n : ℕ) :=
  MvPolynomial (Coefficients.Index m n) k

def specialize (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K]
    (L : Fin m → polyGrading K n 1) : Coeff k m n →+* K :=
  MvPolynomial.eval₂Hom (algebraMap k K) fun a => (L a.1).val.coeff (Finsupp.single a.2 1)

def minor (k : Type u) [CommRing k] (e : Fin m ↪ Fin (n+1)) : Coeff k m n :=
  (Matrix.of fun i j : Fin m => (X (i,e j) : Coeff k m n)).det

def independentOpen (k : Type u) [Field k] (m n : ℕ) :
    (Coefficients.space k (Coefficients.Index m n)).Opens :=
  ⨆ e : Fin m ↪ Fin (n+1), PrimeSpectrum.basicOpen (minor k e)

theorem coefficientPoint_mem_basicOpen (k : Type u) [Field k] {K : Type u}
    [Field K] [Algebra k K] (L : Fin m → polyGrading K n 1) (r : Coeff k m n) :
    specPoint (specialize k L) (IsLocalRing.closedPoint K) ∈
      (PrimeSpectrum.basicOpen r : (Coefficients.space k (Coefficients.Index m n)).Opens) ↔ specialize k L r ≠ 0 := by
  change r ∉ (PrimeSpectrum.comap (specialize k L) (IsLocalRing.closedPoint K)).asIdeal ↔ _
  rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
  change ¬ specialize k L r ∈ IsLocalRing.maximalIdeal K ↔ _
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not, isUnit_iff_ne_zero]

theorem specialize_minor (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K]
    (L : Fin m → polyGrading K n 1) (e : Fin m ↪ Fin (n+1)) :
    specialize k L (minor k e) =
      (Matrix.of fun i j : Fin m => (L i).val.coeff (Finsupp.single (e j) 1)).det := by
  rw [minor, RingHom.map_det]
  congr 1
  ext i j
  simp [specialize]

private theorem off_linear_support {K : Type u} [Field K] (l : polyGrading K n 1)
    (v : Fin (n+1) →₀ ℕ) (h : ¬ ∃ j : Fin (n+1), Finsupp.single j 1 = v) :
    l.val.coeff v = 0 := by
  by_contra hn
  have degree := (show l.val.IsHomogeneous 1 from l.2).degree_eq_sum_deg_support
    (mem_support_iff.mpr hn)
  obtain ⟨j, hj⟩ := (Finsupp.sum_eq_one_iff v).mp degree.symm
  exact h ⟨j, hj.symm⟩

theorem linear_expand {K : Type u} [Field K] (l : polyGrading K n 1) :
    ∑ j : Fin (n+1), C (l.val.coeff (Finsupp.single j 1)) * X j = l.val := by
  classical
  apply MvPolynomial.ext
  intro v
  rw [coeff_sum]
  by_cases hv : ∃ j : Fin (n+1), Finsupp.single j 1 = v
  · obtain ⟨j, rfl⟩ := hv
    simp [coeff_C_mul, coeff_X, Finsupp.single_eq_single_iff]
  · have different (j : Fin (n+1)) : Finsupp.single j 1 ≠ v := fun h => hv ⟨j, h⟩
    simp [coeff_C_mul, coeff_X, different, off_linear_support l v hv]

theorem coefficientPoint_mem_independentOpen (k : Type u) [Field k] {K : Type u}
    [Field K] [Algebra k K] (L : Fin m → polyGrading K n 1) :
    specPoint (specialize k L) (IsLocalRing.closedPoint K) ∈ independentOpen k m n ↔
      LinearIndependent K L := by
  classical
  let M : Matrix (Fin (n+1)) (Fin m) K := fun j i => (L i).val.coeff (Finsupp.single j 1)
  constructor
  · intro mem
    obtain ⟨e, he⟩ := TopologicalSpace.Opens.mem_iSup.mp mem
    have hn := (coefficientPoint_mem_basicOpen k L _).mp he
    rw [specialize_minor] at hn
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    have mulZero : Matrix.vecMul c
        (Matrix.of fun i j : Fin m => (L i).val.coeff (Finsupp.single (e j) 1)) = 0 := by
      funext j
      have v := congrArg (fun p : polyGrading K n 1 => p.val.coeff (Finsupp.single (e j) 1)) hc
      simp only [Submodule.coe_sum, Submodule.coe_smul, MvPolynomial.coeff_sum,
        MvPolynomial.coeff_smul, smul_eq_mul, ZeroMemClass.coe_zero, MvPolynomial.coeff_zero] at v
      simpa [Matrix.vecMul, dotProduct] using v
    exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero hn mulZero)
  · intro h
    have inj : ∀ c : Fin m → K, M.mulVec c = 0 → c = 0 := by
      intro c hc
      have van : ∑ i, c i • L i = 0 := by
        apply Subtype.ext
        apply MvPolynomial.ext
        intro v
        simp only [Submodule.coe_sum, Submodule.coe_smul, MvPolynomial.coeff_sum,
          MvPolynomial.coeff_smul, smul_eq_mul, ZeroMemClass.coe_zero]
        change _ = (0 : K)
        by_cases hv : ∃ j : Fin (n+1), Finsupp.single j 1 = v
        · obtain ⟨j, rfl⟩ := hv
          have eqn := congrFun hc j
          simp only [M, Matrix.mulVec, dotProduct, Pi.zero_apply] at eqn
          rw [← eqn]
          exact Finset.sum_congr rfl fun i _ => mul_comm _ _
        · exact Finset.sum_eq_zero fun i _ => by rw [off_linear_support (L i) v hv, mul_zero]
      exact funext (Fintype.linearIndependent_iff.mp h c van)
    obtain ⟨g, hg⟩ := (Matrix.toLin' M).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot'.mpr inj)
    let N := LinearMap.toMatrix' g
    have inv : N * M = 1 := by
      simpa only [N, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_id]
        using congrArg LinearMap.toMatrix' hg
    obtain ⟨e, he⟩ := Stacks.Smooth.JacobianCriterion.exists_isUnit_det_submatrix_of_mul_eq_one
      M N inv
    apply TopologicalSpace.Opens.mem_iSup.mpr
    refine ⟨e, (coefficientPoint_mem_basicOpen k L _).mpr ?_⟩
    rw [specialize_minor]
    have eqn : (Matrix.of fun i j : Fin m => (L i).val.coeff (Finsupp.single (e j) 1)) =
        (M.submatrix e id).transpose := by ext i j; rfl
    rw [eqn, Matrix.det_transpose]
    exact he.ne_zero

variable {k : Type u} [Field k]

abbrev degrees (m : ℕ) := fun _ : Fin m => (1 : ℕ)

def universal (k : Type u) [Field k] (m n : ℕ) : Forms (Coeff k m n) n (degrees m) :=
  fun i => ⟨∑ j : Fin (n+1), C (X (i,j) : Coeff k m n) * X j,
    IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X _ j⟩

theorem specializes (L : Coefficients.Rows k m n) (i : Fin m) :
    MvPolynomial.map (specialize k L) (universal k m n i).val = (L i).val := by
  refine Eq.trans ?_ (linear_expand (L i))
  change MvPolynomial.map (specialize k L)
    (∑ j : Fin (n+1), C (X (i,j) : Coeff k m n) * X j) = _
  simp [specialize,map_sum]

theorem scalar (L : Coefficients.Rows k m n) :
    (specialize k L).comp C = RingHom.id k :=
  RingHom.ext (fun a => by simp [specialize])

variable {J : Type} (A : Quadrics k n J)

abbrev sectionData (L : Coefficients.Rows k m n) :=
  MovingCut.cut (d := degrees m) A L

abbrev family (m : ℕ) :=
  project (liftQuadrics (Coefficients.Index m n) A) (universal k m n)

theorem presented (L : Coefficients.Rows k m n) :
    Presented (family A m) (Coefficients.point L) (model (sectionData A L)) := by
  obtain ⟨g,sq,_⟩ := MovingCut.fibre A (universal k m n) (specialize k L) (scalar L) L (specializes L)
  exact ⟨g,sq⟩

variable [IsAlgClosed k]

/-- Smooth expected-dimensional sections of a fixed variety covered by
polynomial charts. Each marked equation is kept in its given coordinates. -/
theorem compare {β : Type} (t : β → Fin (n+1)) (vars : β → Type u)
    (fin : ∀ b, Finite (vars b))
    (φ : ∀ b, MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (vars b) k)
    (onto : ∀ b, Function.Surjective (φ b))
    (ker : ∀ b, RingHom.ker (φ b).toRingHom =
      RingHom.ker (chartPresentation (MovingCut.fixedIdeal A).subschemeι (t b)))
    (count : ∀ b, Nat.card (vars b) = 3 + m)
    (cover : ∀ L : Coefficients.Rows k m n,
      (⨆ b, subschemeChart (sectionData A L).subschemeι (t b)) = ⊤)
    (good : ∀ L : Coefficients.Rows k m n, LinearIndependent k L →
      Smooth (model (sectionData A L)).map → topologicalKrullDim (model (sectionData A L)).obj = 3 →
      FanoMember (model (sectionData A L)))
    (X Z : SchemeOverField k) {L M : Coefficients.Rows k m n}
    (il : LinearIndependent k L) (el : Embedded X n (sectionData A L)) (dl : topologicalKrullDim X.obj = 3)
    (im : LinearIndependent k M) (em : Embedded Z n (sectionData A M)) (dm : topologicalKrullDim Z.obj = 3) :
    DeformationEquivalent X Z := by
  letI : IsProper (family A m) := MovingCut.proper _ _
  letI : LocallyOfFinitePresentation (family A m) := MovingCut.presentation _ _
  refine Coefficients.compare_rows (m := m) (n := n) (family A m) (sectionData A) (independentOpen k m n)
    (fun B => coefficientPoint_mem_independentOpen k B) (presented A) ?_ good
    X Z il el dl im em dm
  intro B sm dim
  exact MovingCut.near A (universal k m n) (specialize k B) (scalar B) B (specializes B)
    t vars fin φ onto (fun b => (ker b).trans (fixed_kernel A (t b))) count (cover B) sm dim

end
end Linear

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

namespace DegreeFiveSections
open FanoThreefolds.PanelB.Plucker

private theorem chart_count (i : Fin 10) : Nat.card (Variables.{u} i) = 3 + 3 :=
  (Nat.card_congr ((Grassmannian.chartIndexEquiv (k := 3) (n := 5) (plus i)).trans
    Equiv.ulift)).trans (Nat.card_fin 6)

theorem compare (X Z : SchemeOverField k) (hx : DegreeFive X) (hz : DegreeFive Z) :
    DeformationEquivalent X Z := by
  obtain ⟨L,il,el,dl⟩ := hx
  obtain ⟨M,im,em,dm⟩ := hz
  have fin (i : Fin 10) : Finite (Variables.{u} i) :=
    Finite.of_equiv (Fin 6) ((Grassmannian.chartIndexEquiv (k := 3) (n := 5) (plus i)).trans
      Equiv.ulift).symm
  refine Linear.compare (m := 3) (n := 9) (PanelB.pluckerQuadrics k) (id : Fin 10 → Fin 10)
    Variables.{u} fin (chartMap k) (PanelB.sectionChartMap_surjective k) (chartMap_kernel k)
    chart_count (fun A => iSup_subschemeChart_eq_top (PanelB.linearSectionIdeal k A).subschemeι)
    ?_ X Z il el dl im em dm
  intro A ind sm dim
  let I := PanelB.linearSectionIdeal k A
  obtain ⟨v,s,_,d,_,_,_,_,_,_,_,amp,_⟩ :=
    PanelB.smoothDegreeFiveSectionStatement_proved k _ I.subschemeι A ind I.ker_subschemeι sm dim
  exact ⟨v,s,d,amp⟩

end DegreeFiveSections

namespace AdjointSections
open FanoThreefolds.PanelE.GenusTen
open FanoThreefolds.PanelE.GenusTen.Adjoint

theorem compare (X Z : SchemeOverField k) (hx : GenusTen X) (hz : GenusTen Z) :
    DeformationEquivalent X Z := by
  obtain ⟨L,il,el,dl⟩ := hx
  obtain ⟨M,im,em,dm⟩ := hz
  have count : Nat.card Vars.{u} = 3 + 2 := (Nat.card_congr Equiv.ulift).trans (Nat.card_fin 5)
  refine Linear.compare (m := 2) (n := 13) (adjointQuadrics k) pivotIndex
    (fun _ => Vars.{u}) (fun _ => inferInstance) graphAlgebra graphAlgebra_surjective
    graphAlgebra_kernel (fun _ => count)
    (fun A => supplied_cover (sectionIdeal A).subschemeι A (sectionIdeal A).ker_subschemeι)
    ?_ X Z il el dl im em dm
  intro A ind sm dim
  let I := sectionIdeal A
  let s := I.subschemeι ≫ projToSpecCoeff k 13
  obtain ⟨v,sm',_,d,_,_,_,_,_,_,_,amp,_⟩ :=
    (genusTenConstructionStatement_proved k _ s I.subschemeι A ind rfl I.ker_subschemeι sm dim).2
  exact ⟨v,sm',d,amp⟩

end AdjointSections
end FanoThreefolds.PanelF.ConnectedFamilies
