import FanoThreefolds.PanelBLinearSubstitution
import FanoThreefolds.APIGenusEightConstructionUnit47

open MvPolynomial Module
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelB.LinearSection

universe u v w
namespace FanoThreefolds.PanelE.GenusEightRecognition

open API20261208.GenusEight

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

variable {k : Type u} [Field k] {R : Type v} [CommRing R] [Algebra k R]
    {E : Type w} [AddCommGroup E] [Module k E] {m : ℕ}

/-- An arbitrary linear functional on linear forms extends to a polynomial
evaluation over the coefficient field. -/
theorem linear_evaluation (l : One k m →ₗ[k] R) :
    ∃ φ : MvPolynomial (Fin (m+1)) k →ₐ[k] R, ∀ a : One k m, φ a.val = l a := by
  let a (i) := l (variableForm k m i)
  let φ : MvPolynomial (Fin (m+1)) k →ₐ[k] R := aeval a
  have eq : φ.toLinearMap.comp (polyGrading k m 1).subtype = l := by
    refine (variableBasis k m).ext ?_
    intro i
    rw [variableBasis_apply]
    exact aeval_X a i
  exact ⟨φ,fun v => LinearMap.congr_fun eq v⟩

theorem independent_of_tests {ι : Type*} [Fintype ι] (b : ι → E)
    (tests : ∀ v : ι → k, ∃ f : E →ₗ[k] k, ∀ i, f (b i) = v i) :
    LinearIndependent k b := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c zero i
  obtain ⟨l,h⟩ := tests (Pi.single i 1)
  have e := congrArg l zero
  simpa [map_sum,h,Pi.single_apply] using e

theorem basis_tests {ι : Type*} [Fintype ι] {b : ι → E} (ind : LinearIndependent k b)
    (v : ι → k) : ∃ f : E →ₗ[k] k, ∀ i, f (b i) = v i := by
  classical
  let A := Basis.span ind
  let L : Submodule.span k (Set.range b) →ₗ[k] k := A.constr k v
  obtain ⟨f,h⟩ := LinearMap.exists_extend L
  refine ⟨f,fun i => ?_⟩
  have e := LinearMap.congr_fun h (A i)
  have e' : f (A i).val = v i := e.trans (A.constr_basis k v i)
  simpa only [A,Basis.coe_span_apply] using e'

/-- Evaluation compares the actual fifteen equations, including signs
and the order of the columns in the existing Grassmannian model. -/
theorem values_plucker (b : Fin 15 → One k m) (φ : MvPolynomial (Fin (m+1)) k →ₐ[k] R)
    (i : Fin 15) :
    φ (restrictForm b (pluckerQuadrics k i)).val =
      TestSlice.quadValues (fun a => φ (b a).val) i := by
  let ρ := φ.toRingHom.comp (substitution b).toRingHom
  have v : (fun a => ρ (X a)) = fun a => φ (b a).val :=
    funext fun a => congrArg φ (substitution_X b a)
  exact (Frame.eval_quadric ρ i).trans <| by
    rw [v,TestSlice.fifteen_eq_values]

end FanoThreefolds.PanelE.GenusEightRecognition
