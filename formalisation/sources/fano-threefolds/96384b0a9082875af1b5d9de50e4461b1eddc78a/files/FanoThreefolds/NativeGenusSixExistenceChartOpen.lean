import FanoThreefolds.NativeGenusSixExistencePivotQuotient
import FanoThreefolds.NativeGenusSixExistenceChartPullback
import FanoThreefolds.NativeGenusSixExistenceGenericSmooth

open AlgebraicGeometry CategoryTheory MvPolynomial TopologicalSpace
universe u
namespace FanoThreefolds.PanelE.GenusSix.Existence

variable {k : Type u} [Field k] {n : ℕ} {σ : Type u}

theorem specialize_universalEquations {K : Type u} [Field K] [Algebra k K]
    (a : Index n → K) (column : Fin n → Fin 11) (v : Fin 11 → MvPolynomial σ k)
    (i : Equation) :
    MvPolynomial.map (eval₂Hom (algebraMap k K) a) (universalEquations column v i) =
      chartEquations a column (MvPolynomial.map (algebraMap k K) ∘ v) i := by
  let φ := eval₂Hom (algebraMap k K) a
  have coeff : φ ∘ X = a := funext fun t => eval₂Hom_X' _ _ t
  have scalar : φ.comp C = algebraMap k K := RingHom.ext fun r => eval₂Hom_C _ _ r
  have coords : MvPolynomial.map φ ∘ (MvPolynomial.map C ∘ v) =
      MvPolynomial.map (algebraMap k K) ∘ v := by
    funext j
    simp only [Function.comp_apply, MvPolynomial.map_map, scalar]
  unfold universalEquations
  rw [map_chartEquations φ, coeff, coords]

/-- Over a dense open of the original coefficient space the four equations in
a normalized seven-variable chart define a smooth scheme of relative dimension
three at every field-valued tuple in the open. -/
theorem chartDenseOpen [CharZero k] [Fintype σ] (size : Fintype.card σ = 7)
    (column : Fin n → Fin 11) (j : Fin n) (v : Fin 11 → MvPolynomial σ k)
    (pivot : v (column j) = 1) :
    ∃ U : (Space k n).Opens, Dense (U : Set (Space k n)) ∧
      ∀ (K : Type u) [Field K] [Algebra k K] (a : Index n → K),
        coefficientPoint k a (IsLocalRing.closedPoint K) ∈ U →
        SmoothOfRelativeDimension 3
          (chartProjection (chartEquations a column (MvPolynomial.map (algebraMap k K) ∘ v))) := by
  let A := MvPolynomial (Index n) k
  let f := universalEquations column v
  let B := ChartAlgebra f
  let p : A →ₐ[k] B := IsScalarTower.toAlgHom k A B
  let N := Fintype.card (Index n)
  let eA : A ≃ₐ[k] MvPolynomial (Fin N) k :=
    MvPolynomial.renameEquiv k (Fintype.equivFin (Index n))
  obtain ⟨eB⟩ := universalChartPolynomial size column j v pivot
  obtain ⟨U, hd, smooth⟩ := polynomialDenseSmoothThree N eA eB p
  refine ⟨U, hd, ?_⟩
  intro K _ _ a inside
  exact specializedChartSmooth (eval₂Hom (algebraMap k K) a) f _
    (specialize_universalEquations a column v) U smooth inside

/-- The ten normalized direction charts have one common dense coefficient open.
The variable type may depend on the direction of the chart. -/
theorem directionDenseOpen [CharZero k] (s : Fin 10 → Type u) [∀ b, Fintype (s b)]
    (size : ∀ b, Fintype.card (s b) = 7) (column : Fin n → Fin 11)
    (j : Fin 10 → Fin n) (hj : ∀ b, column (j b) = b.succ)
    (v : ∀ b : Fin 10, Fin 11 → MvPolynomial (s b) k) (pivot : ∀ b, v b b.succ = 1) :
    ∃ U : (Space k n).Opens, Dense (U : Set (Space k n)) ∧
      ∀ (K : Type u) [Field K] [Algebra k K] (a : Index n → K),
        coefficientPoint k a (IsLocalRing.closedPoint K) ∈ U →
        ∀ b : Fin 10, SmoothOfRelativeDimension 3
          (chartProjection (chartEquations a column (MvPolynomial.map (algebraMap k K) ∘ v b))) := by
  classical
  choose W dense smooth using fun b =>
    chartDenseOpen (size b) column (j b) (v b) (by rw [hj b, pivot b])
  let U := ⨅ b, W b
  have ne : (U : Set (Space k n)).Nonempty := by
    refine ⟨genericPoint (Space k n), ?_⟩
    dsimp only [U]
    rw [Opens.coe_iInf, Set.mem_iInter]
    intro b
    obtain ⟨y, hy⟩ := (dense b).nonempty
    exact (genericPoint_specializes y).mem_open (W b).isOpen hy
  refine ⟨U, U.isOpen.dense ne, ?_⟩
  intro K _ _ a inside b
  exact smooth b K a ((iInf_le W b : U ≤ W b) inside)

end FanoThreefolds.PanelE.GenusSix.Existence
