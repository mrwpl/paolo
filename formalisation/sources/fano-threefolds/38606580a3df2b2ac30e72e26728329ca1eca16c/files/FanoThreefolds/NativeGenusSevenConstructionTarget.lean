import FanoThreefolds.NativeGenusSevenConstructionModel

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelG.RegularCut (cutTwist)
universe u
namespace FanoThreefolds.PanelE.GenusSeven

def ModelConclusion {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 15)) : Prop :=
  let s := j ≫ projToSpecCoeff k 15
  let H := cutTwist j (1 : ℤ)
  let ω := canonicalBundle s
  let A := sheafDual ω
  IsProjectiveVariety k s ∧ Smooth s ∧ IsIntegral X ∧
    ∃ (dim : topologicalKrullDim X = 3) (_ : IsProper s)
      (_ : Stacks.Ample.IsInvertibleModule X H) (_ : Stacks.Ample.IsInvertibleModule X ω)
      (invA : Stacks.Ample.IsInvertibleModule X A),
      Nonempty (ω ≅ cutTwist j (-1)) ∧ Nonempty (A ≅ H) ∧ Scheme.Modules.IsAmple X H ∧
      Scheme.Modules.IsAmple X A ∧ selfIntersectionNumber k s (𝟙 X) 3 dim.le H = 12 ∧
      selfIntersectionNumber k s (𝟙 X) 3 dim.le A = 12 ∧
      (∀ g : ℤ, selfIntersectionNumber k s (𝟙 X) 3 dim.le A = 2*g-2 ↔ g = 7) ∧
      ∃ iH : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H,
        Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H iH)) ∧
        MMP.Mori.picardNumber s = 1 ∧
        IsGreatest {r : ℤ | 0 < r ∧ ∃ z : X.picardGroup,
          X.picardClass A ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 invA) = r • z} 1

def GenusSevenConstructionStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 15)) [IsClosedImmersion j]
    (L : Fin 7 → polyGrading k 15 1), LinearIndependent k L →
    j.ker = sectionIdeal L → Smooth (j ≫ projToSpecCoeff k 15) →
    topologicalKrullDim X = 3 → ModelConclusion j

end FanoThreefolds.PanelE.GenusSeven
