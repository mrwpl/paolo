import FanoThreefolds.RecognitionGeneration

open AlgebraicGeometry CategoryTheory MonoidalCategory
universe u

namespace FanoThreefolds

@[instance_reducible] noncomputable local instance generationProposalMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- Global generation of the given degree-three half-anticanonical polarization
at every scheme point of the original smooth threefold. -/
def IntrinsicCubicGlobalGenerationStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H],
    Scheme.Modules.IsAmple X H → Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H) →
    selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 3 →
    Stacks.ProjectiveFromSections.GeneratesStalks (id : Γ(H, ⊤) → Γ(H, ⊤))

namespace Audit

/-- The stalkwise linear-combination assertion, with the actual sections and original field. -/
def ExpandedIntrinsicGlobalGeneration : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H],
    let HH : X.Modules := H ⊗ H
    Scheme.Modules.IsAmple X H →
    Nonempty (Stacks.SheafOfModules.dualSheaf X.presheaf X.ringCatSheaf.2
      (Scheme.Hom.relativeDifferentialForms s 3) ≅ HH) →
    intersectionNumber k s (𝟙 X) 3 hd.le (fun _ : Fin 3 => H) = 3 →
    ∀ (x : X) (v : TopCat.Presheaf.stalk (C := Ab.{u}) H.presheaf x),
      ∃ (T : Finset (Γ(H, ⊤))) (a : Γ(H, ⊤) → X.presheaf.stalk x),
        v = ∑ t ∈ T, a t • (H.presheaf.Γgerm x).hom t

example : IntrinsicCubicGlobalGenerationStatement.{u} = ExpandedIntrinsicGlobalGeneration.{u} := rfl

end Audit
end FanoThreefolds
