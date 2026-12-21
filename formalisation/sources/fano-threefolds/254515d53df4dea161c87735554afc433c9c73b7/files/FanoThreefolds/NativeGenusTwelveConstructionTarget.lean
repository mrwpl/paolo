import FanoThreefolds.NativeGenusTwelveConstructionModel

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelG.RegularCut (cutTwist)
universe u

namespace FanoThreefolds.PanelE.GenusTwelve

/-- The supplied source is the literal section over k with its restricted polarization. -/
def SuppliedIdentification {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k orderedDimension))
    (B : Net k) : Prop :=
  let I := sectionIdeal B
  ∃ e : X ≅ I.subscheme, e.hom ≫ I.subschemeι = j ∧
    e.hom ≫ (I.subschemeι ≫ projToSpecCoeff k orderedDimension) = s ∧
    Nonempty ((Scheme.Modules.pullback e.hom).obj (cutTwist I.subschemeι 1) ≅ cutTwist j 1)

/-- The polarization, canonical sheaf, intersection numbers, Picard group and index
are all taken on the supplied threefold over the original field. -/
def ModelConclusion {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k orderedDimension)) : Prop :=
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
      selfIntersectionNumber k s (𝟙 X) 3 d.le H = 22 ∧
      selfIntersectionNumber k s (𝟙 X) 3 d.le A = 22 ∧
      (∀ g : ℤ, selfIntersectionNumber k s (𝟙 X) 3 d.le A = 2 * g - 2 ↔ g = 12) ∧
      ∃ hH : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H,
        Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H hH)) ∧
        MMP.Mori.picardNumber s = 1 ∧
        IsGreatest {r : ℤ | 0 < r ∧ ∃ c : X.picardGroup,
          X.picardClass A ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 invA) =
            r • c} 1

/-- Smooth three-dimensional common isotropic loci of nondegenerate nets
on a seven-dimensional space over the original field. -/
def GenusTwelveConstructionStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (s : X ⟶ Spec (.of k)) (j : X ⟶ Plane k)
    [IsClosedImmersion j] (B : Net k),
    Admissible B → j ≫ projToSpecCoeff k orderedDimension = s → j.ker = sectionIdeal B →
    Smooth s → topologicalKrullDim X = 3 → SuppliedIdentification s j B ∧ ModelConclusion s j

end FanoThreefolds.PanelE.GenusTwelve
