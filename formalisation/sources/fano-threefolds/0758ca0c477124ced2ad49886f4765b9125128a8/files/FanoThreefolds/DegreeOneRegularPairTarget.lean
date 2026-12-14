import FanoThreefolds.PanelBDegreeOneIntegralMember

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
universe u
attribute [local instance] FanoThreefolds.recognitionDivisorInvertible

namespace FanoThreefolds.PanelB.DegreeOne

@[instance_reducible] noncomputable local instance regularPairMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- Two successive integral Cartier cuts on the supplied polarized threefold.
The second surface section is required to lift from the original threefold.
The nonzero restriction records independence from the first section. -/
def RegularPairStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H],
    Scheme.Modules.IsAmple X H → Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H) →
    selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 1 →
    ∃ t : H.sections, t.eval (op ⊤) ≠ 0 ∧
      IsRegularSection X.sheaf.obj X.ringCatSheaf.property t ∧
      let D := zeroScheme X H (t.eval (op ⊤))
      let i := D.subschemeι
      let G := (Scheme.Modules.pullback i).obj H
      letI := isInvertible_pullbackObj i H
      IsIntegral D.subscheme ∧ ∃ z : G.sections, z.eval (op ⊤) ≠ 0 ∧
        IsRegularSection D.subscheme.sheaf.obj D.subscheme.ringCatSheaf.property z ∧
        (∃ b : Γ(H, ⊤), pullbackGlobalSections i H b = z.eval (op ⊤)) ∧
        let C := zeroScheme D.subscheme G (z.eval (op ⊤))
        let j := C.subschemeι
        let q := j ≫ i ≫ s
        let N := (Scheme.Modules.pullback j).obj G
        letI := isInvertible_pullbackObj j G
        IsIntegral C.subscheme ∧ ∃ dim : topologicalKrullDim C.subscheme = 1,
          Module.finrank k (cohomologyOverField k q
            (SheafOfModules.unit C.subscheme.ringCatSheaf) 0) = 1 ∧
          genus q = 1 ∧ invertibleCurveDegree k q dim.le N = 1

end FanoThreefolds.PanelB.DegreeOne

namespace FanoThreefolds.PanelBAudit

/-- Independent expansion, retaining the original third relative differential
forms, actual tensor sheaf, both full closed schemes and genuine intersections. -/
def ExpandedDegreeOneRegularPair : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (Y : Scheme.{u})
    (f : Y ⟶ Spec (.of K)) [IsProjectiveVariety K f] [Smooth f]
    (dimY : topologicalKrullDim Y = 3) (L : Y.Modules) [Stacks.Ample.IsInvertibleModule Y L],
    Scheme.Modules.IsAmple Y L →
    Nonempty (Stacks.SheafOfModules.dualSheaf Y.presheaf Y.ringCatSheaf.2
      (Scheme.Hom.relativeDifferentialForms f 3) ≅ Stacks.SheafOfModules.schemeTensor Y L L) →
    selfIntersectionNumber K f (𝟙 Y) 3 dimY.le L = 1 →
    ∃ firstSection : L.sections, firstSection.eval (op ⊤) ≠ 0 ∧
      IsRegularSection Y.sheaf.obj Y.ringCatSheaf.property firstSection ∧
      let firstIdeal := zeroScheme Y L (firstSection.eval (op ⊤))
      let firstInclusion := firstIdeal.subschemeι
      let firstLine := (Scheme.Modules.pullback firstInclusion).obj L
      letI := isInvertible_pullbackObj firstInclusion L
      IsIntegral firstIdeal.subscheme ∧
        ∃ secondSection : firstLine.sections, secondSection.eval (op ⊤) ≠ 0 ∧
          IsRegularSection firstIdeal.subscheme.sheaf.obj
            firstIdeal.subscheme.ringCatSheaf.property secondSection ∧
          (∃ liftedSection : Γ(L, ⊤),
            pullbackGlobalSections firstInclusion L liftedSection = secondSection.eval (op ⊤)) ∧
          let curveIdeal := zeroScheme firstIdeal.subscheme firstLine (secondSection.eval (op ⊤))
          let curveInclusion := curveIdeal.subschemeι
          let curveToField := curveInclusion ≫ firstInclusion ≫ f
          let curveLine := (Scheme.Modules.pullback curveInclusion).obj firstLine
          letI := isInvertible_pullbackObj curveInclusion firstLine
          IsIntegral curveIdeal.subscheme ∧
            ∃ curveDimension : topologicalKrullDim curveIdeal.subscheme = 1,
              Module.finrank K (cohomologyOverField K curveToField
                (SheafOfModules.unit curveIdeal.subscheme.ringCatSheaf) 0) = 1 ∧
              genus curveToField = 1 ∧
              invertibleCurveDegree K curveToField curveDimension.le curveLine = 1

set_option maxRecDepth 6000 in
example : PanelB.DegreeOne.RegularPairStatement.{u} = ExpandedDegreeOneRegularPair.{u} := rfl

end FanoThreefolds.PanelBAudit
