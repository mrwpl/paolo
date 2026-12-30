import RationalCurves.RadialSequence

/-!
# Direct checks of the polynomial and radial fibre calculations

The sequence required at the input is the evaluated annihilator sequence.
The second statement does not need that sequence or any smoothness.
-/

open Submodule MvPolynomial
namespace RationalCurves.EulerForm

variable {K I J : Type*} [Field K] [Fintype I] {e : ℕ}
  (ω : J → EulerForm K I e) (z : I → K)
  (D : Submodule K (I → K)) (V : Submodule K ((I → K) ⧸ (K ∙ z)))

theorem equations_checked
    (h : Function.Exact
      (Finsupp.linearCombination K (fun j => (ω j).downstairs z)) V.dualRestrict)
    (v : I → K) :
    v ∈ D ⊓ V.comap (K ∙ z).mkQ ↔ v ∈ D ∧
      ∀ j, ∑ i, eval z ((ω j).coeff i) * v i = 0 := by
  simpa only [atPoint_apply, lifted] using lifted_iff D V ω h v

theorem sequence_checked (hz : z ∈ D) (hne : z ≠ 0)
    (hV : V ≤ D.map (K ∙ z).mkQ) :
    Function.Injective (radialMap D V hz) ∧
    Function.Exact (radialMap D V hz) (project D V) ∧
    Function.Surjective (project D V) ∧
    Module.finrank K ↥(D ⊓ V.comap (K ∙ z).mkQ) = Module.finrank K V + 1 :=
  ⟨radial_injective D V hz hne, radial_exact D V hz,
    project_onto D V hV, lifted_rank D V hz hne hV⟩

#check equations_checked
#check sequence_checked
#print axioms radial
#print axioms rescale
#print axioms downstairs_mk
#print axioms span_annihilator
#print axioms kernel_iff
#print axioms lifted_iff
#print axioms radial_injective
#print axioms radial_exact
#print axioms project_onto
#print axioms lifted_rank
#print axioms equations_checked
#print axioms sequence_checked

end RationalCurves.EulerForm
