import FanoThreefolds.PanelGRankOneAssembly

open AlgebraicGeometry CategoryTheory
universe u
namespace FanoThreefolds.PanelG.API20261208

/-- Actual integral Picard group, torsion-free multiplication and compatible numerical divisor group. -/
def PicardComparisonStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3),
    let A := sheafDual (canonicalBundle s)
    letI invA : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
    Scheme.Modules.IsAmple X A → MMP.Mori.picardNumber s = 1 →
    Nonempty (X.picardGroup ≃+ ℤ) ∧
    (∀ n : ℤ, n ≠ 0 → Function.Injective (fun a : X.picardGroup => n • a)) ∧
    ∃ e : X.picardGroup ≃+ MMP.Mori.numericalDivisorGroup s,
      ∀ (L : X.Modules)
        (h : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property L),
        letI := h.toAlgebraicGeometry
        (e (X.picardClass L h)).val = MMP.Mori.NumericalCurveClasses.degree s L

def ExpandedPicardComparisonStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3),
    let A := sheafDual (canonicalBundle s)
    letI invA : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
    Scheme.Modules.IsAmple X A → MMP.Mori.picardNumber s = 1 →
    Nonempty (X.picardGroup ≃+ ℤ) ∧
    (∀ n : ℤ, n ≠ 0 → Function.Injective (fun a : X.picardGroup => n • a)) ∧
    ∃ e : X.picardGroup ≃+ MMP.Mori.numericalDivisorGroup s,
      ∀ (L : X.Modules)
        (h : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property L),
        letI := h.toAlgebraicGeometry
        (e (X.picardClass L h)).val = MMP.Mori.NumericalCurveClasses.degree s L

example : PicardComparisonStatement.{u} = ExpandedPicardComparisonStatement.{u} := rfl
end FanoThreefolds.PanelG.API20261208
