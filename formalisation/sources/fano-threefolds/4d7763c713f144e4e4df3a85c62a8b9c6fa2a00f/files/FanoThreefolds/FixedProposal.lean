import FanoThreefolds.GenerationMembers

open AlgebraicGeometry CategoryTheory MonoidalCategory TopologicalSpace
universe u

namespace FanoThreefolds

@[instance_reducible] noncomputable local instance fixedProposalMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- Every integral closed surface of the original threefold is detected by a
global section of the fundamental polarization. -/
def IntrinsicCubicNoFixedDivisorStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H],
    Scheme.Modules.IsAmple X H → Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H) →
    selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 3 →
    ∀ (P : X.IdealSheafData), IsIntegral P.subscheme → topologicalKrullDim P.subscheme = 2 →
      ∃ t : Γ(H, ⊤), pullbackGlobalSections P.subschemeι H t ≠ 0

namespace Audit

/-- The restriction to each reduced integral closed surface is a nonzero global
section of the actual pullback sheaf on that surface. -/
def ExpandedIntrinsicNoFixedDivisor : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H],
    let HH : X.Modules := H ⊗ H
    Scheme.Modules.IsAmple X H →
    Nonempty (Stacks.SheafOfModules.dualSheaf X.presheaf X.ringCatSheaf.2
      (Scheme.Hom.relativeDifferentialForms s 3) ≅ HH) →
    intersectionNumber k s (𝟙 X) 3 hd.le (fun _ : Fin 3 => H) = 3 →
    ∀ (P : X.IdealSheafData), IsIntegral P.subscheme → topologicalKrullDim P.subscheme = 2 →
      ∃ v : Γ(H, ⊤), (recognitionRestriction s H P.subschemeι) v ≠ 0

example : IntrinsicCubicNoFixedDivisorStatement.{u} = ExpandedIntrinsicNoFixedDivisor.{u} := by
  unfold IntrinsicCubicNoFixedDivisorStatement ExpandedIntrinsicNoFixedDivisor
  simp only [pullbackGlobalSections_eq_pullbackSectionTop] <;> rfl

end Audit
end FanoThreefolds
