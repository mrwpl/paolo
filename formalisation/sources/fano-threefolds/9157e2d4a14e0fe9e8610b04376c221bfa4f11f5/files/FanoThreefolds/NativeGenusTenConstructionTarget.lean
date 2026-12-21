import FanoThreefolds.NativeGenusTenConstructionModel

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelG.RegularCut (cutTwist)
universe u

namespace FanoThreefolds.PanelE.GenusTen

/-- The supplied source is the literal section over k with its restricted polarization. -/
def SuppliedIdentification {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 13))
    (L : Fin 2 → polyGrading k 13 1) : Prop :=
  let I := sectionIdeal L
  ∃ e : X ≅ I.subscheme, e.hom ≫ I.subschemeι = j ∧
    e.hom ≫ (I.subschemeι ≫ projToSpecCoeff k 13) = s ∧
    Nonempty ((Scheme.Modules.pullback e.hom).obj (cutTwist I.subschemeι 1) ≅ cutTwist j 1)

/-- The polarization, canonical sheaf, intersection numbers, Picard group and index
are all taken on the supplied threefold over the original field. -/
def ModelConclusion {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 13)) : Prop :=
  let H := cutTwist j 1
  let w := canonicalBundle s
  let A := sheafDual w
  IsProjectiveVariety k s ∧ Smooth s ∧ IsIntegral X ∧
    ∃ (d : topologicalKrullDim X = 3) (_ : IsProper s)
      (_ : Stacks.Ample.IsInvertibleModule X H)
      (_ : Stacks.Ample.IsInvertibleModule X w)
      (invA : Stacks.Ample.IsInvertibleModule X A),
      Nonempty (w ≅ cutTwist j (-1)) ∧ Nonempty (A ≅ H) ∧
      Scheme.Modules.IsAmple X H ∧ Scheme.Modules.IsAmple X A ∧
      selfIntersectionNumber k s (𝟙 X) 3 d.le H = 18 ∧
      selfIntersectionNumber k s (𝟙 X) 3 d.le A = 18 ∧
      (∀ g : ℤ, selfIntersectionNumber k s (𝟙 X) 3 d.le A = 2 * g - 2 ↔ g = 10) ∧
      ∃ hH : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H,
        Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H hH)) ∧
        MMP.Mori.picardNumber s = 1 ∧
        IsGreatest {r : ℤ | 0 < r ∧ ∃ c : X.picardGroup,
          X.picardClass A ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 invA) =
            r • c} 1

/-- Every smooth three-dimensional section of the split adjoint G₂ model by two
independent hyperplanes has the full polarized genus-ten conclusion. -/
def GenusTenConstructionStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (s : X ⟶ Spec (.of k)) (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 13))
    [IsClosedImmersion j] (L : Fin 2 → polyGrading k 13 1),
    LinearIndependent k L → j ≫ projToSpecCoeff k 13 = s → j.ker = sectionIdeal L →
    Smooth s → topologicalKrullDim X = 3 → SuppliedIdentification s j L ∧ ModelConclusion s j

end FanoThreefolds.PanelE.GenusTen
