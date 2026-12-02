import FanoThreefolds.GenerationMembers

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
universe u
attribute [local instance] FanoThreefolds.recognitionDivisorInvertible

namespace FanoThreefolds.PanelB.DegreeOne

@[instance_reducible] noncomputable local instance memberMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- Every nonzero section of the original polarization cuts an integral closed
subscheme when its degree on an index-two polarized threefold is one. -/
def IntegralMemberStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H],
    Scheme.Modules.IsAmple X H → Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H) →
    selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 1 →
    ∀ t : H.sections, t.eval (op ⊤) ≠ 0 →
      IsIntegral (zeroScheme X H (t.eval (op ⊤))).subscheme

end FanoThreefolds.PanelB.DegreeOne

namespace FanoThreefolds.PanelBAudit

/-- Independent type using the dual of the third relative differential forms and
the genuine tensor sheaf, retaining the full scheme structure of each zero locus. -/
def ExpandedDegreeOneIntegralMember : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (Y : Scheme.{u})
    (f : Y ⟶ Spec (.of K)) [IsProjectiveVariety K f] [Smooth f]
    (dimY : topologicalKrullDim Y = 3) (M : Y.Modules) [Stacks.Ample.IsInvertibleModule Y M],
    Scheme.Modules.IsAmple Y M →
    Nonempty (Stacks.SheafOfModules.dualSheaf Y.presheaf Y.ringCatSheaf.2
      (Scheme.Hom.relativeDifferentialForms f 3) ≅ Stacks.SheafOfModules.schemeTensor Y M M) →
    selfIntersectionNumber K f (𝟙 Y) 3 dimY.le M = 1 →
    ∀ sectionOfM : M.sections, sectionOfM.eval (op ⊤) ≠ 0 →
      IsIntegral (zeroScheme Y M (sectionOfM.eval (op ⊤))).subscheme

set_option maxRecDepth 6000 in
example : PanelB.DegreeOne.IntegralMemberStatement.{u} = ExpandedDegreeOneIntegralMember.{u} := rfl

end FanoThreefolds.PanelBAudit
