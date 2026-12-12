import Mathlib.RingTheory.Smooth.Field
import StacksFrontier.RingTheory.Smooth.JacobianCriterion

open MvPolynomial
namespace FanoThreefolds.PanelE.API20261208.GenusEight.Jets

private theorem fieldSmooth (K L : Type*) [Field K] [Field L] [Algebra K L] [CharZero K] : Algebra.FormallySmooth K L := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis K L
  have := hs.isAlgebraic_field
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have : CharZero (IntermediateField.adjoin K (Set.range ((↑) : s → L))) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have : Algebra.IsSeparable (IntermediateField.adjoin K (Set.range ((↑) : s → L))) L := Algebra.IsAlgebraic.isSeparable_of_perfectField
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hs.1

private theorem map_inj (R S T : Type*) [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T] [Algebra.FormallySmooth S T] : Function.Injective (KaehlerDifferential.mapBaseChange R S T) := by
  have : Subsingleton (Algebra.H1Cotangent S T) := ((Algebra.formallySmooth_iff S T).mp ‹_›).2
  rw [injective_iff_map_eq_zero]; intro x hx
  obtain ⟨x,rfl⟩ := (Algebra.H1Cotangent.exact_δ_mapBaseChange R S T x).mp hx
  rw [Subsingleton.elim x 0,map_zero]

/-- Separability input for choosing the flag of cuts. -/
theorem independent_D {k K ι : Type*} [Field k] [CharZero k] [Field K] [Algebra k K] {s : ι → K} (hs : AlgebraicIndependent k s) :
    LinearIndependent K (fun i => KaehlerDifferential.D k K (s i)) := by
  classical
  let P := MvPolynomial ι k
  let L := FractionRing P
  let ψ : L →+* K := IsLocalization.lift (M := nonZeroDivisors P) (g := (aeval s : P →ₐ[k] K).toRingHom) fun p =>
    IsUnit.mk0 _ fun h => nonZeroDivisors.ne_zero p.2 (hs.eq_zero_of_aeval_eq_zero _ h)
  letI : Algebra L K := ψ.toAlgebra
  have hψ : ∀ p : P, algebraMap L K (algebraMap P L p) = aeval s p := fun p => IsLocalization.lift_eq _ p
  haveI : IsScalarTower k L K := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k P L,hψ,MvPolynomial.algebraMap_eq,aeval_C]
  haveI : Algebra.FormallyEtale P L := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors P)
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  haveI : Algebra.FormallySmooth L K := fieldSmooth L K
  let bL : Module.Basis ι L Ω[L⁄k] := ((KaehlerDifferential.mvPolynomialBasis k ι).baseChange L).map (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k P L)
  have hbL : ∀ i, bL i = KaehlerDifferential.D k L (algebraMap P L (X i)) := by
    intro i
    have hX : KaehlerDifferential.mvPolynomialBasis k ι i = KaehlerDifferential.D k (MvPolynomial ι k) (X i) := by
      apply (KaehlerDifferential.mvPolynomialBasis k ι).repr.injective
      rw [Module.Basis.repr_self, KaehlerDifferential.mvPolynomialBasis_repr_D_X]
    simp only [bL,Module.Basis.map_apply,Module.Basis.baseChange_apply,KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply]
    rw [KaehlerDifferential.mapBaseChange_tmul,one_smul,hX,KaehlerDifferential.map_D]
  let bK := bL.baseChange K
  have h := bK.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr (map_inj k L K))
  have he : (fun i => KaehlerDifferential.D k K (s i)) = KaehlerDifferential.mapBaseChange k L K ∘ bK := by
    funext i; simp [bK,hbL,hψ]
  rwa [he]

theorem minor_iff {K σ : Type*} [Field K] [Fintype σ] {m : ℕ} (M : Matrix σ (Fin m) K) :
    (∃ e : Fin m ↪ σ, (M.submatrix e id).det ≠ 0) ↔ ∀ t, M.mulVec t = 0 → t = 0 := by
  classical
  constructor
  · rintro ⟨e,h⟩ t hz
    let A := M.submatrix e id
    have hu : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr h)
    apply Matrix.mulVec_injective_of_isUnit hu; ext i
    simpa [A,Matrix.mulVec,dotProduct,Matrix.submatrix_apply] using congrFun hz (e i)
  · intro inj
    obtain ⟨g,hg⟩ := (Matrix.toLin' M).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.mpr inj)
    let N := LinearMap.toMatrix' g
    have h : N * M = 1 := by simpa only [N,LinearMap.toMatrix'_comp,LinearMap.toMatrix'_toLin',LinearMap.toMatrix'_id] using congrArg LinearMap.toMatrix' hg
    obtain ⟨e,he⟩ := Stacks.Smooth.JacobianCriterion.exists_isUnit_det_submatrix_of_mul_eq_one M N h
    exact ⟨e,he.ne_zero⟩
end FanoThreefolds.PanelE.API20261208.GenusEight.Jets
