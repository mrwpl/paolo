import RationalCurves.RadialOverlaps

/-! Direct exterior-power statements for the pointwise radial sequence. -/

open Module Submodule exteriorPower RationalCurves.EulerForm
open scoped Classical TensorProduct
namespace RationalCurves.Radial
noncomputable section

variable {K I : Type*} [Field K] {z : I → K} (D : Submodule K (I → K))
    (V : Submodule K ((I → K) ⧸ (K ∙ z))) {d : ℕ}

theorem radial_checked (hz : z ∈ D) (hne : z ≠ 0) (hV : V ≤ D.map (K ∙ z).mkQ)
    (b : Basis (Fin d) K V) :
    ∃ e : (⋀[K]^(d+1) ↥(D ⊓ V.comap (K ∙ z).mkQ)) ≃ₗ[K] (⋀[K]^d ↥V),
      ∀ (c : Basis (Fin d) K V) (v : Fin (d+1) → ↥(D ⊓ V.comap (K ∙ z).mkQ)),
        (v 0).val = z → (∀ j, (K ∙ z).mkQ (v j.succ).val = (c j).val) →
        e (ιMulti K (d+1) v) = ιMulti K d c := by
  refine ⟨radialLine D V hz hne hV b, ?_⟩
  intro c v hv hproj
  let a : Lifts (radialMap D V hz) (project D V) c :=
    ⟨v, Subtype.ext (by change (v 0).val = (1 : K) • z; rw [one_smul, hv]),
      fun j => Subtype.ext (hproj j)⟩
  have he := Lifts.line_independent
    (lifts (radialMap D V hz) (project D V) (project_onto D V hV) b) a
    (radial_injective D V hz hne) (radial_exact D V hz)
  rw [radialLine, he]
  exact a.line_generator _ _

#check @Lifts.frame_coord
#check @Lifts.line_generator
#check @Lifts.weighted
#check @radial_checked
#print axioms Lifts.independent
#print axioms Lifts.span
#print axioms Lifts.frame_coord
#print axioms Lifts.det
#print axioms Lifts.adapted
#print axioms Lifts.line_independent
#print axioms Lifts.line_generator
#print axioms Lifts.weighted
#print axioms Lifts.weighted_independent
#print axioms radialLine
#print axioms radialLine_independent
#print axioms radial_checked

end
end RationalCurves.Radial
