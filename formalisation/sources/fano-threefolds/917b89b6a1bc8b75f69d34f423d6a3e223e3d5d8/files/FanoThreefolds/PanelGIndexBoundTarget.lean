import FanoThreefolds.CubicInvariantsProposal

/- Frozen mathematical contract for the sequential Panel G API campaign. -/
open CategoryTheory AlgebraicGeometry MonoidalCategory
open Stacks.SheafOfModules (schemeTensorPower)
universe u

namespace FanoThreefolds.PanelG

@[instance_reducible] noncomputable local instance indexBoundTargetMonoidal
    (X : Scheme.{u}) : MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- The roadmap's bound for the positive exponent of the actual primitive ample
generator on a smooth rank-one Fano threefold over the original field. -/
def PrimitiveFanoIndexBoundStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (_hd : topologicalKrullDim X = 3) (H : X.Modules)
    [Stacks.Ample.IsInvertibleModule X H]
    (hH : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H)
    [Stacks.Ample.IsInvertibleModule X (sheafDual (canonicalBundle s))],
    Scheme.Modules.IsAmple X (sheafDual (canonicalBundle s)) →
    MMP.Mori.picardNumber s = 1 →
    Scheme.Modules.IsAmple X H →
    Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H hH)) →
    ∀ r : ℤ, 0 < r →
      Nonempty (sheafDual (canonicalBundle s) ≅ schemeTensorPower X H hH r) →
      1 ≤ r ∧ r ≤ 4

/-- The same classification bound in the project's conventional numerical-rho
and exact integral-Picard-divisibility interface. Existence of the exact index
is output, rather than an assumed bounded integer. -/
def RankOneFanoExactIndexBoundStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (_hd : topologicalKrullDim X = 3)
    [Stacks.Ample.IsInvertibleModule X (sheafDual (canonicalBundle s))]
    (hA : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf
      (sheafDual (canonicalBundle s))),
    Scheme.Modules.IsAmple X (sheafDual (canonicalBundle s)) →
    MMP.Mori.picardNumber s = 1 →
    ∃ r : ℤ,
      IsGreatest {n : ℤ | 0 < n ∧ ∃ l : X.picardGroup,
        X.picardClass (sheafDual (canonicalBundle s)) hA = n • l} r ∧
      1 ≤ r ∧ r ≤ 4

def GeneralIndexBoundPackage : Prop :=
  PrimitiveFanoIndexBoundStatement.{u} ∧ RankOneFanoExactIndexBoundStatement.{u}

end FanoThreefolds.PanelG

open CategoryTheory AlgebraicGeometry MonoidalCategory
open Stacks.SheafOfModules (schemeTensorPower)

namespace FanoThreefolds.PanelG.Audit

@[instance_reducible] noncomputable local instance indexBoundAuditMonoidal
    (X : Scheme.{u}) : MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- The roadmap's bound for the positive exponent of the actual primitive ample
generator on a smooth rank-one Fano threefold over the original field. -/
def ExpandedPrimitiveFanoIndexBoundStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (_hd : topologicalKrullDim X = 3) (H : X.Modules)
    [Stacks.Ample.IsInvertibleModule X H]
    (hH : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H)
    [Stacks.Ample.IsInvertibleModule X ((Stacks.SheafOfModules.dualSheaf X.presheaf X.ringCatSheaf.2
      (Scheme.Hom.relativeDifferentialForms s 3)))],
    Scheme.Modules.IsAmple X ((Stacks.SheafOfModules.dualSheaf X.presheaf X.ringCatSheaf.2
      (Scheme.Hom.relativeDifferentialForms s 3))) →
    MMP.Mori.picardNumber s = 1 →
    Scheme.Modules.IsAmple X H →
    Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H hH)) →
    ∀ r : ℤ, 0 < r →
      Nonempty ((Stacks.SheafOfModules.dualSheaf X.presheaf X.ringCatSheaf.2
      (Scheme.Hom.relativeDifferentialForms s 3)) ≅ schemeTensorPower X H hH r) →
      1 ≤ r ∧ r ≤ 4

/-- The same classification bound in the project's conventional numerical-rho
and exact integral-Picard-divisibility interface. Existence of the exact index
is output, rather than an assumed bounded integer. -/
def ExpandedRankOneFanoExactIndexBoundStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (_hd : topologicalKrullDim X = 3)
    [Stacks.Ample.IsInvertibleModule X ((Stacks.SheafOfModules.dualSheaf X.presheaf X.ringCatSheaf.2
      (Scheme.Hom.relativeDifferentialForms s 3)))]
    (hA : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf
      ((Stacks.SheafOfModules.dualSheaf X.presheaf X.ringCatSheaf.2
      (Scheme.Hom.relativeDifferentialForms s 3)))),
    Scheme.Modules.IsAmple X ((Stacks.SheafOfModules.dualSheaf X.presheaf X.ringCatSheaf.2
      (Scheme.Hom.relativeDifferentialForms s 3))) →
    MMP.Mori.picardNumber s = 1 →
    ∃ r : ℤ,
      IsGreatest {n : ℤ | 0 < n ∧ ∃ l : X.picardGroup,
        X.picardClass ((Stacks.SheafOfModules.dualSheaf X.presheaf X.ringCatSheaf.2
      (Scheme.Hom.relativeDifferentialForms s 3))) hA = n • l} r ∧
      1 ≤ r ∧ r ≤ 4

def ExpandedGeneralIndexBoundPackage : Prop :=
  ExpandedPrimitiveFanoIndexBoundStatement.{u} ∧ ExpandedRankOneFanoExactIndexBoundStatement.{u}

/- Definitional equality checks compare the named and independently expanded contracts. -/
example : FanoThreefolds.PanelG.PrimitiveFanoIndexBoundStatement.{u} = ExpandedPrimitiveFanoIndexBoundStatement.{u} := rfl
example : FanoThreefolds.PanelG.RankOneFanoExactIndexBoundStatement.{u} = ExpandedRankOneFanoExactIndexBoundStatement.{u} := rfl
example : FanoThreefolds.PanelG.GeneralIndexBoundPackage.{u} = ExpandedGeneralIndexBoundPackage.{u} := rfl

end FanoThreefolds.PanelG.Audit
