import FanoThreefolds.NativeGenusTenConstructionSlice
import FanoThreefolds.NativeGenusTenConstructionCutRing

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart
open FanoThreefolds.PanelE.PointProjAtlas (coordRatio overlap_eq_basicOpen)
open FanoThreefolds.PanelE.GenusSeven.Existence (mem_chart_basicOpen_iff)

universe u
namespace FanoThreefolds.PanelE.GenusTen.Adjoint.Slice
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type u} [Field k] {R : Type*} [CommRing R]

/-- The five homogeneous linear forms, in their original coordinate order. -/
def rows (k : Type u) [Field k] : Fin 5 → Lin k :=
  let x : Fin 14 → Lin k := fun a => ⟨X a, isHomogeneous_X k a⟩
  ![x 1, x 2, x 5, x 3 + x 0, x 4 + x 0]

theorem rows_zero (φ : MvPolynomial (Fin 14) k →+* R) :
    (∀ b, φ (rows k b).val = 0) ↔ conditions (φ ∘ X) := by
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2, (map_add φ (X 3) (X 0)).symm.trans (h 3),
      (map_add φ (X 4) (X 0)).symm.trans (h 4)⟩
  · rintro ⟨hj, hq, he, hi, hf⟩ b
    fin_cases b
    · exact hj
    · exact hq
    · exact he
    · exact (map_add φ (X 3) (X 0)).trans hi
    · exact (map_add φ (X 4) (X 0)).trans hf

def liftedX (k : Type u) [Field k] (a : Fin 5) : MvPolynomial Vars.{u} k := X (ULift.up a)

/-- Restricting the literal linear forms to the first chart gives exactly the
five graph equations after any ring homomorphism on the parameter ring. -/
theorem evaluated_zero (φ : MvPolynomial Vars.{u} k →+* R) :
    (∀ b, φ (evaluateRow 0 (rows k b)) = 0) ↔ conditions (graph (φ ∘ liftedX k)) := by
  let e := MvPolynomial.renameEquiv k (Equiv.ulift : Vars.{u} ≃ Fin 5).symm
  let ψ := φ.comp e.toRingHom
  let f := ψ.comp (eval₂Hom C (chartVector 0 (X (R := k))))
  have hit : ψ ∘ (X (R := k)) = φ ∘ liftedX k := by
    funext a
    exact congrArg φ (rename_X (Equiv.ulift : Vars.{u} ≃ Fin 5).symm a)
  have coords : f ∘ X = graph (φ ∘ liftedX k) := by
    have ev : f ∘ X = ψ ∘ chartVector 0 (X (R := k)) :=
      funext fun a => congrArg ψ (eval₂Hom_X' C _ a)
    exact ev.trans ((chartVector_map ψ 0 X).trans (congrArg (chartVector 0) hit))
  rw [← coords, ← rows_zero]
  apply forall_congr'
  intro b
  rw [evaluateRow_graph] <;> rfl

/-- Every point of the projective test slice is already on the first chart. -/
theorem slice_chart_top {Y : Scheme.{u}} (j : Y ⟶ Plane k) [IsClosedImmersion j]
    (ker : j.ker = cut (rows k)) : subschemeChart j 0 = ⊤ := by
  have adj : adjointIdeal k ≤ j.ker := by rw [ker, cut]; exact le_sup_left
  apply top_unique
  intro y _
  have cov : y ∈ ⨆ i : Fin 6, subschemeChart j (pivotIndex i) := by
    rw [pivot_cover j adj]
    trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp cov
  let t := pivotIndex i
  let V := subschemeChart j t
  have aff : IsAffineOpen V := isAffineOpen_subschemeChart j t
  let z : V := ⟨y, hi⟩
  let P := aff.primeIdealOf z
  let φ := Ideal.Quotient.mk P.asIdeal
  have h : conditions (φ ∘ coordRatio j t) := by
    let f := φ.comp ((chartPresentation j t).comp (dehomCoeff k t))
    apply (rows_zero f).mp
    intro b
    have le : PanelG.RegularCut.equationIdeal (rows k b) ≤ j.ker := by
      rw [ker, cut]
      exact (le_iSup (fun a => PanelG.RegularCut.equationIdeal (rows k a)) b).trans le_sup_right
    exact (congrArg φ (chart_form_zero j _ le t)).trans (map_zero φ)
  have ne : φ (coordRatio j t t) ≠ 0 := by
    intro bad
    have mem : coordRatio j t t ∈ P.asIdeal := Ideal.Quotient.eq_zero_iff_mem.mp bad
    rw [coordRatio, dehomCoeff_X_self, map_one] at mem
    exact P.isPrime.one_notMem mem
  have outside : coordRatio j t 0 ∉ P.asIdeal :=
    fun inside => pivot_ne _ h i ne (Ideal.Quotient.eq_zero_iff_mem.mpr inside)
  have hit : y ∈ Y.basicOpen (coordRatio j t 0) :=
    (mem_chart_basicOpen_iff aff z _).mpr outside
  rw [← overlap_eq_basicOpen] at hit
  exact hit.2

end
end FanoThreefolds.PanelE.GenusTen.Adjoint.Slice
